# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Tests for value-level shrinking (`with_shrinker`,
`Shrinker.shrink_values`)."""

from std.memory import ArcPointer
from std.os import getenv
from std.testing import TestSuite, assert_equal, assert_true

from proptest import *
from proptest.internal.provider import Constants, Provider


def _scramble(x: Int) raises -> Int:
    """A bijection of 0..1000 that hides the order: simpler choices don't
    make smaller values."""
    return (x * 7919) % 1001


def _smaller(v: Int) raises -> List[Int]:
    """0, half, and one less."""
    if v <= 0:
        return []
    return [0, v // 2, v - 1]


def _none(v: Int) raises -> List[Int]:
    return []


def _same(v: Int) raises -> List[Int]:
    return [v]


def _at_least_10(v: Int) raises -> Bool:
    return v >= 10


def _settings() -> Settings:
    return Settings(max_examples=2000, database=None)


def _replay[
    S: Strategy
](strategy: S, choices: List[ChoiceValue]) raises -> S.Value:
    var data = ConjectureData(
        choices.copy(), Provider(Random(0), ArcPointer(Constants()))
    )
    return data.draw(strategy)


def test_the_integrated_shrinker_alone_stops_short() raises:
    # x = 1 is the simplest choice that maps to a value >= 10
    assert_equal(
        find(map(integers(0, 1000), _scramble), _at_least_10, _settings()), 912
    )


def test_values_shrink_with_the_shrink_function() raises:
    var v = find(
        with_shrinker(map(integers(0, 1000), _scramble), _smaller), _at_least_10
    )
    assert_equal(v, 10)


def test_generation_takes_no_shrink_steps() raises:
    def bigger(v: Int) -> List[Int]:
        return [v + 1000]

    var s = with_shrinker(integers(0, 10), bigger)
    for seed in range(200):
        assert_true(example(s, UInt64(seed)) <= 10)


def test_no_candidates_leaves_the_value() raises:
    assert_equal(
        find(
            with_shrinker(map(integers(0, 1000), _scramble), _none),
            _at_least_10,
            _settings(),
        ),
        912,
    )


def test_a_shrink_function_that_never_ends_is_cut_off() raises:
    var settings = Settings(max_examples=2000, database=None, max_shrinks=50)
    assert_equal(
        find(
            with_shrinker(map(integers(0, 1000), _scramble), _same),
            _at_least_10,
            settings,
        ),
        912,
    )


def test_each_value_in_a_list_shrinks() raises:
    def all_big(xs: List[Int]) -> Bool:
        if len(xs) < 3:
            return False
        for x in xs:
            if x < 10:
                return False
        return True

    var v = find(
        lists(with_shrinker(map(integers(0, 1000), _scramble), _smaller)),
        all_big,
    )
    assert_equal(v, [10, 10, 10])


def test_given_reports_the_shrunk_value() raises:
    def prop(x: Int) raises:
        if x >= 10:
            raise Error(String("x was ", x))

    var msg = String()
    try:
        given(
            with_shrinker(map(integers(0, 1000), _scramble), _smaller),
            prop,
            _settings(),
        )
    except e:
        msg = String(e)
    # Almost every scrambled value is >= 10, so explain's random
    # variations of x often all fail too, and x gets the comment
    # "or any other generated value" (about one run in six)
    assert_true(
        "given(10)" in msg or " 10,  # or any other generated value\n" in msg,
        msg,
    )
    assert_true("x was 10" in msg, msg)


def test_session_shrink_shrinks_values() raises:
    var s = with_shrinker(map(integers(0, 1000), _scramble), _smaller)

    def test(mut data: ConjectureData) raises {s}:
        if data.draw(s) >= 10:
            raise Error("too big")

    var session = Session(test, Settings(seed=UInt64(1), database=None))
    var failure = session.generate()
    while not failure.failed():
        failure = session.generate()
    var shrunk = session.shrink(failure)
    assert_equal(_replay(s, shrunk.choices()), 10)
    # it is the failure the session reports
    assert_equal(_replay(s, session.failures()[0].choices()), 10)
    var report = session.report()
    assert_equal(_replay(s, report.failures[0][].choices()), 10)


def test_value_shrinks_are_saved_and_replayed() raises:
    var path = String(".proptest/test-db-", getenv("USER", "x"))
    var key = String("test_value_shrinks_are_saved_and_replayed")
    var db = ExampleDatabase(path)
    for c in db.fetch(key):
        db.delete(key, c)
    var s = with_shrinker(map(integers(0, 1000), _scramble), _smaller)

    def test(mut data: ConjectureData) raises {s}:
        if data.draw(s) >= 10:
            raise Error("too big")

    var settings = Settings(
        seed=UInt64(1), database=path, database_key=key, max_examples=2000
    )
    var first = run_test(test, settings, "first")
    assert_equal(len(first.failures), 1)
    assert_equal(_replay(s, first.failures[0][].choices()), 10)
    var saved = db.fetch(key)
    assert_equal(len(saved), 1)
    assert_equal(_replay(s, saved[0]), 10)
    var second = run_test(test, settings, "second")
    assert_equal(second.exit_reason, "reused shrunk failures from the database")
    assert_equal(_replay(s, second.failures[0][].choices()), 10)
    for c in db.fetch(key):
        db.delete(key, c)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
