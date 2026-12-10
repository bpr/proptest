# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Tests for the runner kit (`proptest/runners.mojo`)."""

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
    ExampleDatabase,
    Session,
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


def test_reuse_replays_saved_failures() raises:
    var path = String(".proptest/test-db-", getenv("USER", "x"))
    var key = String("test_reuse_replays_saved_failures")
    var db = ExampleDatabase(path)
    for c in db.fetch(key):
        db.delete(key, c)
    var settings = Settings(seed=UInt64(1), database=path, database_key=key)
    var first = Session(_at_least_100, settings)
    var tc = first.run(_ints(400))
    assert_true(tc.failed())
    var second = Session(_at_least_100, settings)
    second.reuse()
    assert_equal(len(second.failures()), 1)
    assert_true(second.failures()[0].choices() == _ints(400))
    for c in db.fetch(key):
        db.delete(key, c)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
