# fuzz_target / FuzzTarget.fuzz_one_input: running a property on inputs
# from a byte-level fuzzer. Ported in spirit from
# hypothesis/tests/cover/test_fuzz_one_input.py.

from std.memory import bitcast
from std.os import abort, getenv
from std.testing import TestSuite, assert_equal, assert_true, assert_false

from proptest import *
from proptest.internal.mutate import choice_keys
from proptest.internal.choice import BOOLEAN, ChoiceValue
from proptest.internal.data import Result
from proptest.internal.engine import ConjectureRunner
from proptest.internal.exec_index import ExecIndex


struct Bytes(Movable):
    """A deterministic stream of pseudo-random byte strings."""

    var state: UInt64

    def __init__(out self, seed: UInt64):
        self.state = seed

    def next_u64(mut self) -> UInt64:
        self.state = self.state * 6364136223846793005 + 1442695040888963407
        var z = self.state
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
        return z ^ (z >> 31)

    def next(mut self, max_len: Int) -> List[UInt8]:
        var n = Int(self.next_u64() % UInt64(max_len + 1))
        var out = List[UInt8](capacity=n)
        for _ in range(n):
            out.append(UInt8(self.next_u64() & 0xFF))
        return out^


def no_db() -> Settings:
    return Settings(database=None)


def test_a_passing_input_returns_canonical_bytes_that_replay_it() raises:
    var seen = List[String]()

    def prop(x: Int, xs: List[Int], s: String, b: Bool) raises {mut seen}:
        seen.append(String(x, " ", xs, " ", repr(s), " ", b))

    var target = fuzz_target(
        integers(),
        lists(integers(-3, 1000), max_size=8),
        text(max_size=5),
        booleans(),
        prop,
        no_db(),
    )
    var gen = Bytes(1)
    var valid = 0
    for _ in range(2000):
        var input = gen.next(80)
        seen.clear()
        var out = target.fuzz_one_input(input)
        if not out:
            continue
        valid += 1
        var canonical = out.take()
        assert_true(len(canonical) <= len(input))
        var first = seen[len(seen) - 1]
        var again = target.fuzz_one_input(canonical)
        assert_true(Bool(again))
        assert_equal(again.value(), canonical)
        assert_equal(seen[len(seen) - 1], first)
    assert_true(valid > 100, String(valid))


def test_floats_round_trip_bit_for_bit() raises:
    var seen = List[UInt64]()

    def prop(x: Float64, y: Float64) raises {mut seen}:
        seen.append(bitcast[DType.uint64](x))
        seen.append(bitcast[DType.uint64](y))

    var target = fuzz_target(floats(), floats(-1.0, 1e10), prop, no_db())
    var gen = Bytes(2)
    var special = 0
    for _ in range(3000):
        seen.clear()
        var out = target.fuzz_one_input(gen.next(20))
        if not out:
            continue
        var x = bitcast[DType.float64](seen[0])
        if x != x or x == 0 or abs(x) == Float64.max or abs(x) < 1e-300:
            special += 1
        var a = seen[0]
        var b = seen[1]
        seen.clear()
        _ = target.fuzz_one_input(out.value())
        assert_equal(seen[0], a)
        assert_equal(seen[1], b)
    # NaNs, zeros, infinities and subnormals all occur
    assert_true(special > 0, String(special))


def test_too_few_bytes_is_an_invalid_input() raises:
    var calls = 0

    def prop(x: Int) raises {mut calls}:
        calls += 1

    var target = fuzz_target(integers(0, 1000), prop, no_db())
    assert_false(Bool(target.fuzz_one_input(List[UInt8]())))
    assert_false(Bool(target.fuzz_one_input([UInt8(1)])))
    assert_equal(calls, 0)
    assert_true(Bool(target.fuzz_one_input([UInt8(1), UInt8(2)])))
    assert_equal(calls, 1)


def test_a_rejected_input_returns_none() raises:
    def prop(x: Int) raises:
        assume(x % 2 == 0)

    var target = fuzz_target(integers(0, 255), prop, no_db())
    assert_true(Bool(target.fuzz_one_input([UInt8(4)])))
    assert_false(Bool(target.fuzz_one_input([UInt8(5)])))


def test_integers_read_their_bytes_big_endian() raises:
    var got = List[Int]()

    def prop(x: Int) raises {mut got}:
        got.append(x)

    var target = fuzz_target(integers(10, 10 + 65535), prop, no_db())
    var out = target.fuzz_one_input([UInt8(1), UInt8(2), UInt8(99)])
    assert_equal(got[0], 10 + 258)
    # the unused trailing byte is dropped
    assert_equal(out.value(), [UInt8(1), UInt8(2)])


def test_a_failure_is_raised_and_saved_for_given_to_replay() raises:
    var db = String(".proptest/test-fuzz-db-", getenv("USER", "x"))
    var key = String("test_a_failure_is_raised_and_saved")

    def prop(xs: List[Int]) raises:
        if len(xs) >= 3:
            fail("three or more")

    var settings = Settings(database=db, database_key=key)
    var target = fuzz_target(lists(integers(0, 255)), prop, settings)
    var gen = Bytes(3)
    var failures = 0
    for _ in range(200):
        try:
            _ = target.fuzz_one_input(gen.next(40))
        except e:
            assert_true("three or more" in String(e), String(e))
            failures += 1
    assert_true(failures > 0)
    # only failures simpler than the last one saved are saved
    var saved = len(ExampleDatabase(db).fetch(key))
    assert_true(saved >= 1 and saved < failures, String(saved, failures))

    # `given` with the same key replays and shrinks them without generating
    var msg = String()
    try:
        given(
            lists(integers(0, 255)),
            prop,
            Settings(
                database=db, database_key=key, phases=Phases(generate=False)
            ),
        )
    except e:
        msg = String(e)
    assert_true("given([0, 0, 0])" in msg, msg)

    # clean up: a passing run drops the stale entries
    def fixed(xs: List[Int]) raises:
        pass

    given(
        lists(integers(0, 255)),
        fixed,
        Settings(database=db, database_key=key, phases=Phases(generate=False)),
    )


def test_fuzz_target_data_draws_interactively() raises:
    var sums = List[Int]()

    def prop(mut data: ConjectureData) raises {mut sums}:
        var n = data.draw(integers(0, 3))
        var total = 0
        for _ in range(n):
            total += data.draw(integers(0, 9))
        sums.append(total)
        if total > 20:
            fail("too big")

    var target = fuzz_target_data(prop, no_db())
    _ = target.fuzz_one_input([UInt8(2), UInt8(4), UInt8(5)])
    assert_equal(sums[0], 9)
    var raised = False
    try:
        _ = target.fuzz_one_input([UInt8(3), UInt8(9), UInt8(9), UInt8(9)])
    except e:
        raised = "too big" in String(e)
    assert_true(raised)


def test_a_crash_in_fork_mode_is_raised() raises:
    def prop(x: Int) raises:
        if x == 7:
            abort("seven")

    var target = fuzz_target(
        integers(0, 255), prop, Settings(database=None, fork=True)
    )
    # a passing input still returns its canonical bytes, rebuilt from the
    # child's log
    assert_equal(
        target.fuzz_one_input([UInt8(3), UInt8(1)]).value(), [UInt8(3)]
    )
    var msg = String()
    try:
        _ = target.fuzz_one_input([UInt8(7)])
    except e:
        msg = String(e)
    assert_true("Crash" in msg, msg)


# ===----------------------------------------------------------------------=== #
# FuzzTarget.fuzz: the built-in fuzz loop
# ===----------------------------------------------------------------------=== #


def test_fuzz_without_a_failure_returns_what_it_did() raises:
    def prop(xs: List[Int], s: String) raises:
        pass

    var target = fuzz_target(
        lists(integers(0, 100)),
        text(),
        prop,
        Settings(database=None, seed=UInt64(1)),
    )
    var report = target.fuzz(max_inputs=2000)
    assert_equal(report.inputs, 2000)
    assert_true(report.valid > 1000, String(report))
    assert_true(report.corpus > 5, String(report))
    assert_true(report.features >= report.corpus, String(report))
    assert_true("2000 inputs" in String(report), String(report))


def test_fuzz_stops_after_its_time() raises:
    def prop(x: Int) raises:
        pass

    var target = fuzz_target(integers(), prop, Settings(database=None))
    var report = target.fuzz(0.3)
    assert_true(report.seconds >= 0.3 and report.seconds < 2, String(report))
    assert_true(report.inputs > 0)


def test_fuzz_is_guided_by_events() raises:
    # Each matching element is an event, so the inputs that get further
    # are kept and mutated: [1, 2, 3, 4, 5] is found a step at a time,
    # where random generation would need about 16**5 tries.
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 15), min_size=5, max_size=5))
        for i in range(5):
            if xs[i] != i + 1:
                return
            data.event(String("matched ", i + 1))
        fail("found it")

    var target = fuzz_target_data(prop, Settings(database=None, seed=UInt64(3)))
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=50_000)
    except e:
        msg = String(e)
    assert_true("found it" in msg, msg)


def test_fuzz_favors_entries_with_rare_features() raises:
    # The noise list's (position, value) events fill the corpus with
    # entries covering common features. Picking parents by the rarity of
    # their features finds the chain in about 33_000 inputs with this seed;
    # picking them uniformly mostly doesn't within 200_000.
    def prop(mut data: ConjectureData) raises:
        var noise = data.draw(lists(integers(0, 15), max_size=12))
        for i in range(len(noise)):
            data.event(String("noise ", i, " ", noise[i]))
        var xs = data.draw(lists(integers(0, 15), min_size=6, max_size=6))
        for i in range(6):
            if xs[i] != i + 1:
                return
            data.event(String("matched ", i + 1))
        fail("found it")

    var target = fuzz_target_data(
        prop, Settings(database=None, seed=UInt64(14))
    )
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=100_000)
    except e:
        msg = String(e)
    assert_true("found it" in msg, msg)


def test_fuzz_keeps_an_entry_only_while_it_is_the_simplest_for_something() raises:
    # Each entry is kept for at least one feature it is the simplest test
    # case to cover, so the corpus can't outgrow the features.
    def prop(xs: List[Int], s: String) raises:
        pass

    var target = fuzz_target(
        lists(integers(0, 100)),
        text(),
        prop,
        Settings(database=None, seed=UInt64(7)),
    )
    var report = target.fuzz(max_inputs=5000)
    assert_true(report.corpus > 5, String(report))
    assert_true(report.corpus <= report.features, String(report))


def _feature_chain(mut data: ConjectureData) raises:
    var xs = data.draw(lists(integers(0, 15), min_size=5, max_size=5))
    for i in range(5):
        if xs[i] != i + 1:
            return
        data.feature(UInt64(i))
    fail("found it")


def test_fuzz_is_guided_by_features() raises:
    # as test_fuzz_is_guided_by_events, with features in place of events
    var target = fuzz_target_data(
        _feature_chain, Settings(database=None, seed=UInt64(3))
    )
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=50_000)
    except e:
        msg = String(e)
    assert_true("found it" in msg, msg)


def test_fuzz_keeps_invalid_test_cases_as_stepping_stones() raises:
    # The features come before an `assume` that passes one time in 64.
    # Keeping the invalid test cases that reach a new feature (Zest's
    # validity fuzzing) finds the bug in about 10_000 inputs with this
    # seed; keeping only valid ones found it with 2 seeds in 30 within
    # 100_000.
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 15), min_size=6, max_size=6))
        var c = data.draw(integers(0, 63))
        var k = 0
        while k < 6 and xs[k] == k + 1:
            data.feature(UInt64(k))
            k += 1
        var s = 0
        for x in xs:
            s += x
        assume(c == (s * 7) % 64)
        if k == 6:
            fail("found it")

    var target = fuzz_target_data(prop, Settings(database=None, seed=UInt64(3)))
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=50_000)
    except e:
        msg = String(e)
    assert_true("found it" in msg, msg)


def test_fuzz_overwrites_runs_of_bytes() raises:
    # A byte string is one choice; havoc overwrites runs of its bytes.
    def prop(mut data: ConjectureData) raises:
        var b = data.draw(binary(max_size=16))
        if len(b) >= 2 and b[0] == UInt8(ord("P")):
            data.feature(1)
            if b[1] == UInt8(ord("T")):
                fail("found it")

    var target = fuzz_target_data(prop, Settings(database=None, seed=UInt64(1)))
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=20_000)
    except e:
        msg = String(e)
    assert_true("found it" in msg, msg)


def test_unguided_fuzzing_only_generates() raises:
    # guided=False is a baseline: every test case is generated afresh, so
    # the chain that guided fuzzing finds (test_fuzz_is_guided_by_features)
    # is out of reach, but features are still counted.
    var target = fuzz_target_data(
        _feature_chain, Settings(database=None, seed=UInt64(3))
    )
    var report = target.fuzz(max_inputs=20_000, guided=False)
    assert_equal(report.inputs, 20_000)
    assert_true(report.features > 0, String(report))


def _nested(mut data: ConjectureData) raises:
    var a = data.draw(lists(lists(integers(0, 9), max_size=4), max_size=4))
    var s = data.draw(text(max_size=5))
    var b = data.draw(integers(0, 1000))
    data.note(String(len(a), " ", s, " ", b))


def _replay_by_key(
    mut runner: ConjectureRunner, values: Dict[UInt64, ChoiceValue]
) -> Result:
    var data = runner.new_data(List[ChoiceValue]())
    data.exec_index = ExecIndex(values.copy())
    return runner.test_function(data)


def test_replaying_by_key_reproduces_the_test_case() raises:
    # the keys computed from a finished test case are the keys its draws
    # had while it ran
    var runner = ConjectureRunner(
        _nested, Settings(database=None, seed=UInt64(1))
    )
    for _ in range(50):
        var data = runner.new_data(List[ChoiceValue]())
        var r = runner.test_function(data)
        var keys = choice_keys(r[])
        assert_equal(len(keys), len(r[].nodes))
        var values = Dict[UInt64, ChoiceValue]()
        for k in range(len(keys)):
            values[keys[k]] = r[].nodes[k].value.copy()
        assert_equal(len(values), len(keys))  # no two choices share a key
        var again = _replay_by_key(runner, values)
        assert_true(again[].choices() == r[].choices())


def test_replaying_by_key_keeps_later_draws_in_place() raises:
    # Ending the first list early shifts every later choice when replayed
    # by position; by key, the integer drawn last keeps its value.
    var runner = ConjectureRunner(
        _nested, Settings(database=None, seed=UInt64(2))
    )
    var checked = 0
    for _ in range(50):
        var data = runner.new_data(List[ChoiceValue]())
        var r = runner.test_function(data)
        ref nodes = r[].nodes
        if nodes[0].constraints.kind != BOOLEAN or nodes[0].value.i == 0:
            continue  # the list is empty already
        var keys = choice_keys(r[])
        var values = Dict[UInt64, ChoiceValue]()
        for k in range(len(keys)):
            values[keys[k]] = nodes[k].value.copy()
        values[keys[0]] = ChoiceValue(boolean=False)
        var again = _replay_by_key(runner, values)
        ref last = again[].nodes[len(again[].nodes) - 1].value
        assert_equal(last.i, nodes[len(nodes) - 1].value.i)
        assert_true(len(again[].nodes) < len(nodes))
        checked += 1
    assert_true(checked > 10, String(checked))


def _shifts(var xs: List[Int]) -> Int:
    """How many elements insertion sort shifts to sort `xs`."""
    var n = 0
    for i in range(1, len(xs)):
        var x = xs[i]
        var j = i
        while j > 0 and xs[j - 1] > x:
            xs[j] = xs[j - 1]
            j -= 1
            n += 1
        xs[j] = x
    return n


def test_fuzz_maximizes_counts() raises:
    # PerfFuzz: keeping the test case with the highest count climbs to a
    # nearly reversed list (60 of the 66 possible shifts), which random
    # generation doesn't reach.
    def prop(mut data: ConjectureData) raises:
        var n = _shifts(data.draw(lists(integers(0, 1000), max_size=12)))
        data.count(7, n)
        if n >= 60:
            fail("slow")

    var target = fuzz_target_data(prop, Settings(database=None, seed=UInt64(1)))
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=30_000)
    except e:
        msg = String(e)
    assert_true("slow" in msg, msg)


def test_fuzz_reports_the_highest_count() raises:
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(booleans(), max_size=10))
        data.count(1, len(xs))
        data.count(2, 0)  # ignored

    var target = fuzz_target_data(prop, Settings(database=None, seed=UInt64(1)))
    var report = target.fuzz(max_inputs=5000)
    assert_equal(report.max_count, 10)
    assert_true("highest count 10" in String(report), String(report))


def test_counts_survive_fork_mode() raises:
    def prop(mut data: ConjectureData) raises:
        data.count(1, len(data.draw(lists(booleans(), max_size=5))))

    var target = fuzz_target_data(
        prop, Settings(database=None, fork=True, seed=UInt64(1))
    )
    var report = target.fuzz(max_inputs=300)
    assert_equal(report.max_count, 5)


def test_features_survive_fork_mode() raises:
    # a shorter chain: each input runs in a child process
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 15), min_size=3, max_size=3))
        for i in range(3):
            if xs[i] != i + 1:
                return
            data.feature(UInt64(i))
        fail("found it")

    var target = fuzz_target_data(
        prop, Settings(database=None, fork=True, seed=UInt64(3))
    )
    var msg = String()
    try:
        # bounded by inputs, not the default 60 seconds: forking each
        # input under `mojo run` can take longer than that
        _ = target.fuzz(seconds=1200, max_inputs=20_000)
    except e:
        msg = String(e)
    assert_true("found it" in msg, msg)


def test_fuzz_shrinks_and_reports_like_given() raises:
    def prop(xs: List[Int]) raises:
        var total = 0
        for x in xs:
            total += x
        if total > 1000:
            fail("too big")

    var target = fuzz_target(
        lists(integers(0, 1000)), prop, Settings(database=None, seed=UInt64(2))
    )
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=5000)
    except e:
        msg = String(e)
    assert_true("Falsifying example" in msg, msg)
    assert_true("given([1, 1000])" in msg, msg)
    assert_true("too big" in msg, msg)


def test_fuzz_finds_boundary_values() raises:
    def prop(x: Int, y: Float64) raises:
        if x == Int(Int64.max) and y != y:
            fail("max and nan")

    var target = fuzz_target(
        integers(), floats(), prop, Settings(database=None, seed=UInt64(4))
    )
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=50_000)
    except e:
        msg = String(e)
    assert_true("max and nan" in msg, msg)


def test_fuzz_saves_its_corpus_for_the_next_run() raises:
    var db = String(".proptest/test-fuzz-db-", getenv("USER", "x"))
    var key = String("test_fuzz_saves_its_corpus")

    def prop(xs: List[Int], b: Bool) raises:
        pass

    var settings = Settings(database=db, database_key=key, seed=UInt64(5))
    var target = fuzz_target(lists(integers(0, 9)), booleans(), prop, settings)
    var first = target.fuzz(max_inputs=1000)
    var saved = len(ExampleDatabase(db).fetch(key + ".fuzz"))
    assert_true(saved > 0 and saved <= first.corpus, String(saved))
    # a new target starts from the saved corpus
    var again = fuzz_target(lists(integers(0, 9)), booleans(), prop, settings)
    var second = again.fuzz(max_inputs=1)
    assert_true(second.corpus >= saved - 1, String(second))
    # clean up
    var store = ExampleDatabase(db)
    for choices in store.fetch(key + ".fuzz"):
        store.delete(key + ".fuzz", choices)


def test_fuzz_reports_a_crash_in_fork_mode() raises:
    def prop(xs: List[Int]) raises:
        if len(xs) >= 2 and xs[0] == xs[1] + 1:
            abort("off by one")

    var target = fuzz_target(
        lists(integers(0, 100)),
        prop,
        Settings(database=None, fork=True, seed=UInt64(6)),
    )
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=3000)
    except e:
        msg = String(e)
    assert_true("Crash" in msg, msg)
    assert_true("given([1, 0])" in msg, msg)


def _long_chain(mut data: ConjectureData) raises:
    # no bug, but new features for a long time
    for i in range(1000):
        if data.draw(integers(0, 3)) != 3:
            return
        data.feature(UInt64(i))


def _nothing(x: Int) raises:
    pass


def test_fuzz_resumes_where_it_stopped() raises:
    var target = fuzz_target_data(
        _long_chain, Settings(database=None, seed=UInt64(1))
    )
    var first = target.fuzz(max_inputs=500)
    var second = target.fuzz(max_inputs=500)
    assert_equal(target.totals().inputs, 1000)
    assert_equal(first.inputs, 500)
    assert_equal(second.inputs, 500)  # this call's, not the total
    assert_true(second.features > first.features, String(first, second))


def _fuzz_all_favors_the_chain(seed: UInt64) raises -> String:
    """Fuzzes three targets together; returns why the long chain didn't
    get most of the time, or "" if it did."""
    var a = fuzz_target(integers(0, 10), _nothing, Settings(database=None))
    var chain = fuzz_target_data(
        _long_chain, Settings(database=None, seed=seed)
    )
    var c = fuzz_target(integers(), _nothing, Settings(database=None))
    var reports = fuzz_all(a, chain, c, max_inputs=10_000)
    assert_equal(len(reports), 3)
    var total = 0
    for r in reports:
        total += r.inputs
    assert_true(total >= 10_000 and total < 10_300, String(total))
    if reports[1].inputs > 3 * (reports[0].inputs + reports[2].inputs):
        return ""
    return String(reports[0], "; ", reports[1], "; ", reports[2])


def test_fuzz_all_gives_its_time_to_targets_finding_new_things() raises:
    # fuzz_all chooses by time per test case, so a slice that the OS
    # preempts makes its target look slow; under load that can starve the
    # chain for a whole run. Retry, so the test fails only if every run
    # goes wrong.
    var why = List[String]()
    for seed in range(2, 5):
        var w = _fuzz_all_favors_the_chain(UInt64(seed))
        if w == "":
            return
        why.append(w^)
    assert_true(False, String("\n").join(why))


def test_fuzz_all_reports_every_failure_after_fuzzing_the_rest() raises:
    def small(x: Int) raises:
        if x > 1000:
            fail("too big")

    def short(s: String) raises:
        if s.byte_length() > 3:
            fail("too long")

    var a = fuzz_target(integers(), small, Settings(database=None))
    var bools = fuzz_target(booleans(), _bool_ok, Settings(database=None))
    var c = fuzz_target(text(), short, Settings(database=None))
    var chain = fuzz_target_data(
        _long_chain, Settings(database=None, seed=UInt64(3))
    )
    var msg = String()
    try:
        _ = fuzz_all(a, bools, c, chain, max_inputs=3000)
    except e:
        msg = String(e)
    assert_true("given(1001)" in msg and "too big" in msg, msg)
    assert_true("too long" in msg, msg)
    # the booleans target ran out of test cases; the chain had the rest
    assert_true(chain.totals().inputs > 1000)
    assert_true(bools.totals().inputs < 10)


def _bool_ok(b: Bool) raises:
    pass


def _rejects_all(x: Int) raises:
    assume(False)


def _rejects_most(x: Int) raises:
    assume(x == 7)


def test_fuzz_raises_when_every_test_case_is_rejected() raises:
    var t = fuzz_target(integers(0, 1000), _rejects_all, no_db())
    var msg = String()
    try:
        _ = t.fuzz(5, max_inputs=300)
    except e:
        msg = String(e)
    assert_true(msg.startswith("Unsatisfiable"), msg)
    # one valid test case is enough to pass
    var u = fuzz_target(integers(0, 10), _rejects_most, no_db())
    var r = u.fuzz(5, max_inputs=300)
    assert_true(r.valid > 0, String(r))


def test_fuzz_all_raises_for_a_target_whose_every_test_case_is_rejected() raises:
    var ok = fuzz_target(integers(), _bool_ok_int, no_db())
    var rejected = fuzz_target(integers(), _rejects_all, no_db())
    var msg = String()
    try:
        _ = fuzz_all(ok, rejected, max_inputs=600)
    except e:
        msg = String(e)
    assert_true("Unsatisfiable" in msg, msg)
    assert_equal(msg.count("Unsatisfiable"), 1, msg)


def _bool_ok_int(x: Int) raises:
    pass


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
