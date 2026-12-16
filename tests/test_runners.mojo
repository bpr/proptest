# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Tests for the runner kit (`proptest/runners.mojo`, `proptest/pools.mojo`)."""

from std.os import getenv
from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from proptest import (
    ChoiceValue,
    Choices,
    ConjectureData,
    CoveragePool,
    ExampleDatabase,
    HeapPool,
    Phases,
    QueuePool,
    SeedPool,
    Session,
    SingletonPool,
    Settings,
    Status,
    TestCase,
    booleans,
    integers,
    lists,
)


def _list(*values: Int) -> Choices:
    """The choices `lists(integers(...))` draws for `values`."""
    var out = Choices()
    for v in values:
        out.append(ChoiceValue(boolean=True))
        out.append(ChoiceValue(integer=Int128(v)))
    out.append(ChoiceValue(boolean=False))
    return out^


def _quiet(seed: UInt64 = 1) -> Settings:
    return Settings(seed=seed, database=None)


def _ints(*values: Int) -> Choices:
    var out = Choices()
    for v in values:
        out.append(ChoiceValue(integer=Int128(v)))
    return out^


def _at_least_100(mut data: ConjectureData) raises:
    var x = data.draw(integers(0, 1000), "x")
    if x >= 100:
        raise Error("too big")


def _sums(mut data: ConjectureData) raises:
    var xs = data.draw(lists(integers(0, 100)), "xs")
    var total = 0
    for x in xs:
        total += x
    data.target(Float64(total), "sum")
    if total > 1000:
        raise Error("sum too big")


def test_generate_runs_the_test() raises:
    var s = Session(_at_least_100, _quiet())
    var failed = 0
    for _ in range(50):
        var tc = s.generate()
        assert_equal(tc.size(), 1)
        if tc.failed():
            failed += 1
            assert_equal(tc.error(), "too big")
            assert_true(tc.origin().byte_length() > 0)
    assert_equal(s.calls(), 50)
    assert_equal(s.valid() + failed, 50)
    assert_true(failed > 0)


def test_the_same_seed_generates_the_same_test_cases() raises:
    var a = Session(_sums, _quiet(7))
    var b = Session(_sums, _quiet(7))
    for _ in range(20):
        assert_true(a.generate().choices() == b.generate().choices())
    assert_equal(a.random.next_u64(), b.random.next_u64())


def test_run_replays_choices_from_the_cache() raises:
    var s = Session(_at_least_100, _quiet())
    var tc = s.run(_ints(5))
    assert_true(tc.status() == Status.VALID)
    assert_equal(s.calls(), 1)
    var again = s.run(tc.choices())
    assert_true(again.choices() == _ints(5))
    assert_equal(s.calls(), 1)
    # a choice out of range is clamped; too few choices overrun
    assert_true(s.run(_ints(5000)).failed())
    assert_true(s.run(Choices()).status() == Status.OVERRUN)
    assert_true(s.run(Choices(), extend=1).size() == 1)


def test_a_cached_failure_keeps_its_error() raises:
    var s = Session(_at_least_100, _quiet())
    assert_equal(s.run(_ints(300)).error(), "too big")
    var calls = s.calls()
    assert_equal(s.run(_ints(300)).error(), "too big")
    assert_equal(s.calls(), calls)


def test_simplest_is_the_simplest_test_case() raises:
    var s = Session(_sums, _quiet())
    var tc = s.simplest()
    assert_true(tc.choices() == [ChoiceValue(boolean=False)])
    assert_equal(tc.score("sum").value(), 0.0)
    assert_false(tc.score("other"))


def test_shrink_finds_the_boundary() raises:
    var s = Session(_at_least_100, _quiet())
    var big = s.run(_ints(900))
    assert_true(big.failed())
    var small = s.shrink(big)
    assert_true(small.choices() == _ints(100), String(small))
    assert_equal(small.error(), "too big")
    assert_true(small.simpler_than(big))
    assert_false(big.simpler_than(small))
    assert_equal(len(s.failures()), 1)
    assert_true(s.failures()[0].choices() == _ints(100))


def test_shrink_rejects_a_passing_test_case() raises:
    var s = Session(_at_least_100, _quiet())
    var ok = s.run(_ints(3))
    with assert_raises(contains="failing test case"):
        _ = s.shrink(ok)


def test_shrink_stops_at_max_calls() raises:
    var s = Session(_sums, _quiet())
    var big = s.run(
        _list(100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100)
    )
    assert_true(big.failed(), String(big))
    var calls = s.calls()
    _ = s.shrink(big, max_calls=5)
    assert_true(s.calls() <= calls + 5, String(s.calls() - calls))


def test_raise_failures_reports_as_given_does() raises:
    var s = Session(_at_least_100, _quiet())
    _ = s.run(_ints(700))
    with assert_raises(contains="Draw 1 (x): 100"):
        s.raise_failures()


def _rejects(mut data: ConjectureData) raises:
    _ = data.draw(integers(0, 1000), "x")
    data.mark_invalid("never valid")


def test_raise_failures_raises_when_every_test_case_was_rejected() raises:
    var s = Session(_rejects, _quiet())
    for _ in range(50):
        _ = s.generate()
    assert_equal(s.valid(), 0)
    with assert_raises(contains="Unsatisfiable"):
        s.raise_failures()
    # a session that has run nothing has nothing to judge
    var empty = Session(_rejects, _quiet())
    empty.raise_failures()


def test_raise_failures_does_nothing_without_failures() raises:
    var s = Session(_at_least_100, _quiet())
    _ = s.run(_ints(7))
    s.raise_failures()
    assert_equal(len(s.failures()), 0)


def test_mutations_vary_the_parent() raises:
    var s = Session(_sums, _quiet())
    var parent = s.run(_list(10, 20, 30))
    assert_true(parent.status() == Status.VALID, parent.error())
    var changed = 0
    var by_key = 0
    for _ in range(50):
        var m = s.mutate(parent)
        if m.choices != parent.choices():
            changed += 1
        if m.by_key:
            by_key += 1
        var tc = s.run(m)
        assert_true(tc.status() != Status.OVERRUN, String(tc))
    assert_true(changed > 25, String(changed))
    assert_true(by_key > 0 and by_key < 50, String(by_key))


def test_a_value_mutation_keeps_its_draws_in_place() raises:
    # a by-key mutation that lengthens the list must not shift later
    # values onto other draws; here every value stays at most 100
    var s = Session(_sums, _quiet(3))
    var parent = s.run(_list(50, 60))
    var checked = 0
    for _ in range(100):
        var m = s.mutate(parent)
        if not m.by_key:
            continue
        var tc = s.run(m)
        var choices = tc.choices()
        var k = 0
        while k + 1 < len(choices) and choices[k].i == 1:
            assert_true(choices[k + 1].i <= 100)
            k += 2
        checked += 1
    assert_true(checked > 10, String(checked))


def test_a_flaky_test_is_detected() raises:
    var calls = 0

    def flaky(mut data: ConjectureData) raises {mut calls}:
        _ = data.draw(integers(0, 10))
        calls += 1
        if calls == 2:
            raise Error("only the second time")

    var s = Session(flaky, _quiet())
    _ = s.run(_ints(3), extend=1)
    with assert_raises(contains="Flaky"):
        _ = s.run(_ints(3), extend=1)


def test_the_session_keeps_what_the_test_captures_alive() raises:
    # without the session owning the test, `xs` would be freed once the
    # session is built (its last visible use), and the junk list would
    # take its memory
    var xs = List[Int](length=1000, fill=1)
    var seen = 0

    def total(mut data: ConjectureData) raises {xs, mut seen}:
        _ = data.draw(booleans())
        seen = 0
        for x in xs:
            seen += x

    var s = Session(total, _quiet())
    var junk = List[Int](length=1000, fill=5)
    _ = s.generate()
    assert_equal(seen, 1000)
    assert_equal(junk[0], 5)


def test_exhausted_after_every_test_case() raises:
    def one_bool(mut data: ConjectureData) raises:
        _ = data.draw(booleans())

    var s = Session(one_bool, _quiet())
    var n = 0
    while not s.exhausted() and n < 10:
        _ = s.generate()
        n += 1
    assert_true(s.exhausted())
    assert_equal(n, 2)
    # it still runs test cases, now random ones
    _ = s.generate()
    assert_equal(s.calls(), 3)


def _fresh_db(key: String) raises -> Settings:
    """Settings with a database in which `key` holds nothing."""
    var path = String(".proptest/test-db-", getenv("USER", "x"))
    var db = ExampleDatabase(path)
    for c in db.fetch(key):
        db.delete(key, c)
    return Settings(seed=UInt64(1), database=path, database_key=key)


def _clear(settings: Settings) raises:
    var db = ExampleDatabase(settings.database.value())
    var key = settings.database_key
    for c in db.fetch(key):
        db.delete(key, c)


def _is_400(mut data: ConjectureData) raises:
    var x = data.draw(integers(0, 1000), "x")
    if x == 400:
        raise Error("x is 400")


def test_reuse_replays_saved_failures() raises:
    var settings = _fresh_db("test_reuse_replays_saved_failures")
    var first = Session(_at_least_100, settings)
    var tc = first.run(_ints(400))
    assert_true(tc.failed())
    var second = Session(_at_least_100, settings)
    second.reuse()
    assert_equal(len(second.failures()), 1)
    assert_true(second.failures()[0].choices() == _ints(400))
    _clear(settings)


def test_a_session_replays_saved_failures_before_its_first_test_case() raises:
    var settings = _fresh_db("test_a_session_replays_saved_failures_first")
    var first = Session(_is_400, settings)
    assert_true(first.run(_ints(400)).failed())
    var second = Session(_is_400, settings)
    # the simplest test case passes; the saved failure was replayed first
    assert_false(second.simplest().failed())
    assert_equal(second.calls(), 2)
    var found = second.failures()
    assert_equal(len(found), 1)
    assert_true(found[0].choices() == _ints(400))
    # replayed once: reuse() now does nothing
    second.reuse()
    assert_equal(second.calls(), 2)
    _clear(settings)


def test_a_sessions_report_includes_saved_failures() raises:
    var settings = _fresh_db("test_a_sessions_report_includes_saved_failures")
    var first = Session(_is_400, settings)
    assert_true(first.run(_ints(400)).failed())
    # nothing run, but the saved failure is replayed and reported
    var second = Session(_is_400, settings)
    var report = second.report()
    assert_equal(len(report.errors), 1)
    assert_true("x is 400" in report.errors[0], report.errors[0])
    var third = Session(_is_400, settings)
    with assert_raises(contains="x is 400"):
        third.raise_failures()
    _clear(settings)


def test_a_session_without_the_reuse_phase_replays_nothing() raises:
    var settings = _fresh_db("test_a_session_without_the_reuse_phase")
    var first = Session(_is_400, settings)
    assert_true(first.run(_ints(400)).failed())
    var off = settings.copy()
    off.phases = Phases(reuse=False)
    var second = Session(_is_400, off)
    _ = second.simplest()
    assert_equal(second.calls(), 1)
    assert_equal(len(second.failures()), 0)
    _clear(settings)


def test_a_saved_failure_that_now_passes_is_deleted() raises:
    var settings = _fresh_db("test_a_saved_failure_that_now_passes")
    var first = Session(_is_400, settings)
    assert_true(first.run(_ints(400)).failed())
    var db = ExampleDatabase(settings.database.value())
    assert_equal(len(db.fetch(settings.database_key)), 1)
    # the bug is fixed: the replay passes, and the failure is forgotten
    var second = Session(_at_least_100_fixed, settings)
    _ = second.simplest()
    assert_equal(len(second.failures()), 0)
    assert_equal(len(db.fetch(settings.database_key)), 0)


def _at_least_100_fixed(mut data: ConjectureData) raises:
    _ = data.draw(integers(0, 1000), "x")


# ===----------------------------------------------------------------------=== #
# Seed pools
# ===----------------------------------------------------------------------=== #


def _sum_score(tc: TestCase) -> Float64:
    return tc.score("sum").or_else(0.0)


def _unkept_mutation[
    P: SeedPool
](mut pool: P, mut s: Session, parent: TestCase) raises -> Bool:
    """Offer `pool` a test case no better than `parent`, as a mutation of
    it."""
    return pool.offer(s.run(_list(0)), parent)


def test_a_heap_pool_mutates_its_best_until_its_energy_runs_out() raises:
    var s = Session(_sums, _quiet())
    var pool = HeapPool(_sum_score, energy=2)
    assert_false(Bool(pool.sample(s.random)))  # empty: generate
    var a = s.run(_list(10))
    var b = s.run(_list(30))
    assert_true(pool.offer(a, None))
    assert_true(pool.offer(b, None))
    # only an improvement on the best is kept
    assert_false(pool.offer(s.run(_list(20)), None))
    assert_equal(len(pool), 2)
    var parent = pool.sample(s.random).value()
    assert_equal(parent.choices(), b.choices())
    assert_false(_unkept_mutation(pool, s, parent))
    assert_equal(pool.sample(s.random).value().choices(), b.choices())
    assert_false(_unkept_mutation(pool, s, parent))
    # two unkept mutations: b is dropped, a is next
    assert_equal(len(pool), 1)
    assert_equal(pool.sample(s.random).value().choices(), a.choices())
    assert_equal(pool.best().value().choices(), a.choices())


def test_an_invalid_test_case_is_not_kept_and_spends_energy() raises:
    def small(mut data: ConjectureData) raises:
        var x = data.draw(integers(0, 100))
        if x > 50:
            data.mark_invalid()
        data.target(Float64(x), "x")

    def score(tc: TestCase) -> Float64:
        return tc.score("x").or_else(0.0)

    var s = Session(small, _quiet())
    var pool = HeapPool(score, energy=1)
    var a = s.run(_ints(5))
    assert_true(pool.offer(a, None))
    var invalid = s.run(_ints(80))
    assert_equal(invalid.status(), Status.INVALID)
    assert_false(pool.offer(invalid, a))
    assert_equal(len(pool), 0)


def test_a_fifo_queue_pool_takes_turns() raises:
    var s = Session(_sums, _quiet())
    var pool = QueuePool(_sum_score, energy=2)
    var a = s.run(_list(10))
    var b = s.run(_list(30))
    assert_true(pool.offer(a, None))
    assert_true(pool.offer(b, None))
    assert_equal(pool.sample(s.random).value().choices(), a.choices())
    assert_false(_unkept_mutation(pool, s, a))
    assert_equal(pool.sample(s.random).value().choices(), b.choices())
    assert_false(_unkept_mutation(pool, s, b))
    assert_false(_unkept_mutation(pool, s, a))
    assert_equal(len(pool), 1)
    assert_equal(pool.best().value().choices(), b.choices())


def test_a_lifo_queue_pool_mutates_the_newest() raises:
    var s = Session(_sums, _quiet())
    var pool = QueuePool(_sum_score, energy=2, lifo=True)
    var a = s.run(_list(10))
    var b = s.run(_list(30))
    _ = pool.offer(a, None)
    _ = pool.offer(b, None)
    assert_equal(pool.sample(s.random).value().choices(), b.choices())
    assert_false(_unkept_mutation(pool, s, b))
    assert_equal(pool.sample(s.random).value().choices(), b.choices())
    assert_false(_unkept_mutation(pool, s, b))
    assert_equal(pool.sample(s.random).value().choices(), a.choices())
    # with b gone, a test case need only beat a
    assert_true(pool.offer(s.run(_list(20)), None))


def test_singleton_pools() raises:
    var s = Session(_sums, _quiet())
    var a = s.run(_list(10))
    # static: mutated for ever
    var static = SingletonPool(_sum_score)
    assert_true(static.offer(a, None))
    for _ in range(5):
        assert_false(_unkept_mutation(static, s, a))
    assert_equal(static.sample(s.random).value().choices(), a.choices())
    # monotonic: generates once the energy runs out, keeps the best
    var monotonic = SingletonPool(_sum_score, energy=1)
    _ = monotonic.offer(a, None)
    assert_false(_unkept_mutation(monotonic, s, a))
    assert_false(Bool(monotonic.sample(s.random)))
    assert_equal(monotonic.best().value().choices(), a.choices())
    assert_false(monotonic.offer(s.run(_list(5)), None))
    # resetting: starts over
    var resetting = SingletonPool(_sum_score, energy=1, resetting=True)
    _ = resetting.offer(a, None)
    assert_false(_unkept_mutation(resetting, s, a))
    assert_false(Bool(resetting.best()))
    assert_true(resetting.offer(s.run(_list(5)), None))


def test_energy_must_be_positive() raises:
    with assert_raises(contains="energy"):
        _ = HeapPool(_sum_score, energy=0)
    with assert_raises(contains="energy"):
        _ = QueuePool(_sum_score, energy=-2)


def test_the_coverage_pool_keeps_new_coverage() raises:
    var s = Session(_sums, _quiet())
    var pool = CoveragePool()
    assert_true(pool.offer(s.run(_list(10)), None))
    # the same test case covers nothing new
    assert_false(pool.offer(s.run(_list(10)), None))
    assert_true(Bool(pool.best()))


def test_the_coverage_pool_mutates_each_pick_energy_times() raises:
    var s = Session(_sums, _quiet())
    var pool = CoveragePool(energy=3)
    for n in range(1, 6):
        var xs = Choices()
        for _ in range(n):
            xs.append(ChoiceValue(boolean=True))
            xs.append(ChoiceValue(integer=Int128(n)))
        xs.append(ChoiceValue(boolean=False))
        _ = pool.offer(s.run(xs), None)
    assert_true(len(pool) > 1)
    var picks = List[Int]()
    while len(picks) < 30:
        var p = pool.sample(s.random)
        if p:  # None: generate afresh, which spends no energy
            picks.append(p.value().result[].id)
    for i in range(0, 30, 3):
        assert_equal(picks[i + 1], picks[i])
        assert_equal(picks[i + 2], picks[i])
    with assert_raises(contains="energy"):
        _ = CoveragePool(energy=0)


def _pool_runner[
    P: SeedPool, F: def(mut ConjectureData) raises
](var test: F, var pool: P, max_calls: Int) raises -> Int:
    """The paper's targeted runner: the calls it took to fail, or -1."""
    var s = Session(test^, _quiet())
    while s.calls() < max_calls:
        var parent = pool.sample(s.random)
        var tc = s.run(s.mutate(parent.value())) if parent else s.generate()
        if tc.failed():
            return s.calls()
        _ = pool.offer(tc, parent)
    return -1


def test_a_heap_pool_runner_climbs_to_a_failure() raises:
    def big_sum(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 100), max_size=40), "xs")
        var total = 0
        for x in xs:
            total += x
        data.target(Float64(total), "sum")
        if total > 3000:
            raise Error("sum too big")

    # it takes about 250 test cases; generating alone doesn't fail in
    # 20_000 (measured with seeds 1 to 5)
    var calls = _pool_runner(big_sum, HeapPool(_sum_score, energy=20), 2000)
    assert_true(calls > 0, String(calls))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
