# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Contracts: properties of proptest itself, each for a class of bugs
rather than one reported case.

Each property here is the oracle of entries in `regressions/`: a fixed
bug, put back in on purpose (see `regressions/README.md`). With an
entry's injection applied, its oracles must fail; on the clean tree they
pass. They run proptest under proptest, with fixed seeds, so they fail
the same way every time."""

from std.tempfile import TemporaryDirectory
from std.testing import TestSuite, assert_true
from std.utils.numerics import nextafter

from proptest import *
from proptest.internal.floats import next_down, next_up
from proptest.strategies.core import Floats, Floats32, Integers


def _outer(max_examples: Int) -> Settings:
    """Settings for a contract's own run: fixed seed, no database."""
    return Settings(
        seed=UInt64(20261215), database=None, max_examples=max_examples
    )


def _inner(seed: Int, max_examples: Int = 100) -> Settings:
    """Settings for a run a contract checks: quiet, seeded by the outer
    draw."""
    return Settings(
        seed=UInt64(seed),
        database=None,
        max_examples=max_examples,
        verbosity=Verbosity.quiet,
    )


# ===----------------------------------------------------------------------=== #
# generator-domain: a ranged strategy draws inside its range, or refuses a
# range that holds no value
# ===----------------------------------------------------------------------=== #


def _nudge(x: Float64, steps: Int) -> Float64:
    """`x` moved `steps` floats up (or down, if negative)."""
    var y = x
    for _ in range(steps):
        y = next_up(y)
    for _ in range(-steps):
        y = next_down(y)
    return y


def _has_f32(lo: Float64, hi: Float64) -> Bool:
    """Whether a `Float32` value lies in `[lo, hi]` (worked out apart from
    `floats32`'s own rounding)."""
    var a = Float32(lo)
    if Float64(a) < lo:
        a = nextafter(a, Float32.max)
    return Float64(a) <= hi


def _draw_bound(mut data: ConjectureData) raises -> Float64:
    """A bound near a `Float32` value: on it, or a few `Float64` steps
    off, where it rounds to a `Float32` on either side."""
    var base = Float64(Float32(data.draw(floats(-1000.0, 1000.0))))
    return _nudge(base, data.draw(integers(-3, 3)))


def _check_floats32(lo: Float64, hi: Float64) raises:
    var empty = not _has_f32(lo, hi)
    var s: Floats32
    try:
        s = floats32(lo, hi)
    except e:
        assert_true(
            empty and String(e).startswith("InvalidArgument"),
            String("floats32(", lo, ", ", hi, ") raised ", e),
        )
        return
    assert_true(
        not empty,
        String(
            "floats32(", lo, ", ", hi, ") accepted a range without Float32s"
        ),
    )
    for seed in range(20):
        var x = Float64(example(s, UInt64(seed)))
        assert_true(
            lo <= x and x <= hi,
            String("floats32(", lo, ", ", hi, ") drew ", x),
        )


comptime _MIN_NORMAL = 2.2250738585072014e-308


def _subnormal(x: Float64) -> Bool:
    return x != 0 and abs(x) < _MIN_NORMAL


def _check_floats(lo: Float64, hi: Float64, allow_subnormal: Bool) raises:
    var call = String(
        "floats(", lo, ", ", hi, ", allow_subnormal=", allow_subnormal, ")"
    )
    var empty = lo > hi
    if not allow_subnormal and not empty:
        # zero, or a normal at either end
        empty = not (
            (lo <= 0 and hi >= 0) or hi >= _MIN_NORMAL or lo <= -_MIN_NORMAL
        )
    var s: Floats
    try:
        s = floats(lo, hi, allow_subnormal=allow_subnormal)
    except e:
        assert_true(
            empty and String(e).startswith("InvalidArgument"),
            String(call, " raised ", e),
        )
        return
    assert_true(not empty, String(call, " accepted a range without values"))
    for seed in range(20):
        var x = example(s, UInt64(seed))
        assert_true(
            lo <= x and x <= hi and (allow_subnormal or not _subnormal(x)),
            String(call, " drew ", x),
        )


def _check_integers(lo: Int, hi: Int) raises:
    var empty = lo > hi
    var s: Integers
    try:
        s = integers(lo, hi)
    except e:
        assert_true(
            empty and String(e).startswith("InvalidArgument"),
            String("integers(", lo, ", ", hi, ") raised ", e),
        )
        return
    assert_true(
        not empty,
        String("integers(", lo, ", ", hi, ") accepted an empty range"),
    )
    for seed in range(20):
        var x = example(s, UInt64(seed))
        assert_true(
            lo <= x and x <= hi, String("integers(", lo, ", ", hi, ") drew ", x)
        )


def _check_list_sizes(lo: Int, hi: Int) raises:
    var empty = lo > hi
    try:
        _ = lists(booleans(), min_size=lo, max_size=hi)
    except e:
        assert_true(
            empty and String(e).startswith("InvalidArgument"),
            String("lists(min_size=", lo, ", max_size=", hi, ") raised ", e),
        )
        return
    assert_true(
        not empty,
        String("lists(min_size=", lo, ", max_size=", hi, ") was accepted"),
    )
    var s = lists(booleans(), min_size=lo, max_size=hi)
    for seed in range(20):
        var n = len(example(s, UInt64(seed)))
        assert_true(
            lo <= n and n <= hi,
            String("lists(min_size=", lo, ", max_size=", hi, ") drew ", n),
        )


def test_a_ranged_strategy_draws_inside_its_range_or_refuses_an_empty_one() raises:
    """Every strategy with bounds draws only values within them; given
    bounds that hold no value, it raises `InvalidArgument` when built.
    Bounds are drawn near `Float32` values, a few `Float64` steps either
    side, and often close together: a few `Float64` steps apart, so that
    many ranges hold no `Float32`, or a few `Float32` steps apart, so that
    most draws land next to a bound. `floats` also gets bounds near the
    subnormals, with and without `allow_subnormal`."""

    def prop(mut data: ConjectureData) raises:
        var kind = data.draw(integers(0, 3), "kind")
        if kind == 1 and data.draw(booleans()):
            # bounds near the subnormals, which the smallest normal
            # (about 222.5e-310) may cut off
            var lo = Float64(data.draw(integers(-300, 300))) * 1e-310
            var hi = lo + Float64(data.draw(integers(-2, 300))) * 1e-310
            data.note(String("lo=", lo, " hi=", hi))
            _check_floats(lo, hi, data.draw(booleans()))
        elif kind <= 1:
            var lo = _draw_bound(data)
            var hi: Float64
            var width = data.draw(integers(0, 2))
            if width == 0:
                # a few Float64 steps from lo: often no Float32 between
                hi = _nudge(lo, data.draw(integers(-2, 8)))
            elif width == 1:
                # a few Float32 steps from lo, so that draws land next to
                # the bounds, where rounding to Float32 can cross them
                var f = Float32(lo)
                for _ in range(data.draw(integers(0, 4))):
                    f = nextafter(f, Float32.max)
                hi = _nudge(Float64(f), data.draw(integers(-3, 3)))
            else:
                hi = _draw_bound(data)
            data.note(String("lo=", lo, " hi=", hi))
            if kind == 0:
                _check_floats32(lo, hi)
            else:
                _check_floats(lo, hi, data.draw(booleans()))
        elif kind == 2:
            var lo = data.draw(integers(-1000, 1000))
            var hi = lo + data.draw(integers(-3, 1000))
            _check_integers(lo, hi)
        else:
            var lo = data.draw(integers(0, 8))
            var hi = data.draw(integers(0, 8))
            _check_list_sizes(lo, hi)

    given_data(prop, _outer(400))


# ===----------------------------------------------------------------------=== #
# verdict-evidence: a run in which every test case was rejected doesn't
# pass, whatever drives it
# ===----------------------------------------------------------------------=== #


def _never(x: Int) -> Bool:
    return False


def _not_a_multiple_of_4(x: Int) -> Bool:
    return x % 4 != 0


def _verdict(driver: Int, how: Int, all_rejected: Bool, seed: Int) -> String:
    """Run a test that rejects every test case (or a quarter of them),
    driven by `given_data`, a `Session`, `FuzzTarget.fuzz` or `fuzz_all`;
    rejecting with `assume`, a filter, or `mark_invalid`. Returns the
    error raised ("" if the run passed)."""

    def test(mut data: ConjectureData) raises {var how, var all_rejected}:
        var x: Int
        if how == 1:
            if all_rejected:
                x = data.draw(filter(integers(0, 999), _never))
            else:
                x = data.draw(filter(integers(0, 999), _not_a_multiple_of_4))
        else:
            x = data.draw(integers(0, 999))
        var reject = all_rejected or x % 4 == 0
        if how == 0:
            assume(not reject)
        elif how == 2 and reject:
            data.mark_invalid("rejected")

    return _drive(driver, test, _inner(seed))


def _drive[
    T: def(mut ConjectureData) raises
](driver: Int, var test: T, settings: Settings) -> String:
    """Run `test` with `settings`, driven by `given_data` (driver 0), a
    `Session` that generates 100 test cases (1), `FuzzTarget.fuzz` (2) or
    `fuzz_all` (3), with at most 200 test cases. Returns the error raised
    ("" if the run passed)."""
    try:
        if driver == 0:
            given_data(test, settings)
        elif driver == 1:
            var s = Session(test^, settings)
            for _ in range(100):
                _ = s.generate()
            s.raise_failures()
        elif driver == 2:
            var t = fuzz_target_data(test^, settings)
            _ = t.fuzz(10, max_inputs=200)
        else:
            var t = fuzz_target_data(test^, settings)
            _ = fuzz_all(t, max_inputs=200)
    except e:
        return String(e)
    return String()


def test_a_runs_verdict_matches_what_its_test_cases_did() raises:
    """A run in which test cases ran and every one was rejected (by
    `assume`, a filter or `mark_invalid`) raises: `Unsatisfiable`, or a
    health check that says the same. A run in which a quarter were
    rejected passes. The same for every driver: `given_data`, a runner kit
    `Session`, `FuzzTarget.fuzz` and `fuzz_all`."""

    def prop(mut data: ConjectureData) raises:
        var driver = data.draw(integers(0, 3), "driver")
        var how = data.draw(integers(0, 2), "how")
        var all_rejected = data.draw(booleans(), "all_rejected")
        var seed = data.draw(integers(0, 1 << 30), "seed")
        var error = _verdict(driver, how, all_rejected, seed)
        if all_rejected:
            assert_true(
                error.startswith("Unsatisfiable")
                or "Unsatisfiable" in error
                or "FailedHealthCheck" in error,
                String("every test case was rejected, but the run passed"),
            )
        else:
            assert_true(
                error.byte_length() == 0,
                String("a quarter of the test cases were rejected: ", error),
            )

    given_data(prop, _outer(60))


# ===----------------------------------------------------------------------=== #
# report-failure-kept: the failures a report shows are the test's own,
# whatever the strategies' helper functions do
# ===----------------------------------------------------------------------=== #


def _scramble(x: Int) raises -> Int:
    """A bijection of 0..1000 that hides the order, so that value-level
    shrink steps get taken."""
    return (x * 7919) % 1001


def _halves(v: Int) raises -> List[Int]:
    if v <= 0:
        return []
    return [v // 2, v - 1]


def _raises_below_500(v: Int) raises -> List[Int]:
    if v < 500:
        raise Error("shrinker bug")
    return [v // 2, v - 1]


def _raises_always(v: Int) raises -> List[Int]:
    raise Error("shrinker bug")


def _no_candidates(v: Int) raises -> List[Int]:
    return []


def _failure_report[
    F: def(Int) raises -> List[Int]
](var f: F, threshold: Int, located: Bool, seed: Int) raises -> RunReport:
    """The report of a test failing when its value reaches `threshold`,
    with a plain `Error` or (`located`) an assertion; its value comes from
    `with_shrinker(..., f)`."""
    var s = with_shrinker(map(integers(0, 1000), _scramble), f^)

    def test(mut data: ConjectureData) raises {s, threshold, located}:
        var x = data.draw(s)
        if x >= threshold:
            if located:
                assert_true(False, String("x was ", x))
            raise Error(String("x was ", x))

    return run_test(test, _inner(seed, 200), "contract")


def test_a_report_shows_the_tests_own_failure() raises:
    """A test with one way to fail reports one failure, with the test's
    own error, whatever the `with_shrinker` function does: shrink well,
    find no candidates, or raise on some values or all of them."""

    def prop(mut data: ConjectureData) raises:
        var threshold = data.draw(integers(1, 900), "threshold")
        var located = data.draw(booleans(), "located")
        var f = data.draw(integers(0, 3), "shrink function")
        var seed = data.draw(integers(0, 1 << 30), "seed")
        var report: RunReport
        if f == 0:
            report = _failure_report(_halves, threshold, located, seed)
        elif f == 1:
            report = _failure_report(
                _raises_below_500, threshold, located, seed
            )
        elif f == 2:
            report = _failure_report(_raises_always, threshold, located, seed)
        else:
            report = _failure_report(_no_candidates, threshold, located, seed)
        assert_true(
            len(report.failures) == 1,
            String(len(report.failures), " failures reported"),
        )
        assert_true(
            "x was " in report.errors[0],
            String("the failure reported: ", report.errors[0]),
        )

    given_data(prop, _outer(40))


# ===----------------------------------------------------------------------=== #
# report-exit-reason: a run's exit reason says why it stopped
# ===----------------------------------------------------------------------=== #


def test_a_runs_exit_reason_says_why_it_stopped() raises:
    """A passing run that stops at `max_examples` says so only if it ran
    exactly that many valid test cases; one that `check_coverage` kept
    going past them says that coverage did."""

    def prop(mut data: ConjectureData) raises:
        var max_examples = data.draw(integers(5, 100), "max_examples")
        var checked = data.draw(booleans(), "check_coverage")
        var percent = data.draw(sampled_from([5, 10, 20, 30, 40]), "percent")
        var seed = data.draw(integers(0, 1 << 30), "seed")

        def test(mut d: ConjectureData) raises {percent}:
            var a = d.draw(booleans())
            _ = d.draw(integers())  # so the search space can't run out
            d.cover(Float64(percent), a, "a")

        var settings = _inner(seed, max_examples)
        settings.verbosity = Verbosity.quiet
        if checked:
            settings.check_coverage = Confidence()
        var report = run_test(test, settings, "contract")
        data.note(
            String(
                "valid=",
                report.valid,
                " exit_reason=",
                report.exit_reason,
            )
        )
        if report.exit_reason == "max_examples":
            assert_true(
                report.valid == max_examples,
                String(
                    "stopped for max_examples=",
                    max_examples,
                    " after ",
                    report.valid,
                    " valid test cases",
                ),
            )
        if report.valid > max_examples:
            assert_true(
                "check_coverage" in report.exit_reason,
                String(
                    "went past max_examples, then said: ", report.exit_reason
                ),
            )

    given_data(prop, _outer(60))


# ===----------------------------------------------------------------------=== #
# replay: a failure one run saves, the next run of the same test replays,
# whatever drives either run
# ===----------------------------------------------------------------------=== #


def _replay_run(
    driver: Int,
    fails_from: Int,
    fails_at: Int,
    seed: Int,
    db: String,
    key: String,
) -> String:
    """Run a test that fails when `x >= fails_from` (if that isn't -1) or
    `x == fails_at`, saying "x was <x>", with the database at `db` under
    `key`. Returns the error raised ("" if the run passed)."""

    def test(mut data: ConjectureData) raises {var fails_from, var fails_at}:
        var x = data.draw(integers(0, 1 << 40), "x")
        if (fails_from >= 0 and x >= fails_from) or x == fails_at:
            raise Error(String("x was ", x, "."))

    var settings = _inner(seed)
    settings.database = db
    settings.database_key = key
    return _drive(driver, test, settings)


def _reported_x(error: String) -> Int:
    """The `x` in "x was <x>." in `error`, or -1."""
    var parts = error.split("x was ")
    if len(parts) < 2:
        return -1
    var n = 0
    var digits = 0
    for b in parts[1].as_bytes():
        if b < 48 or b > 57:
            break
        n = n * 10 + Int(b - 48)
        digits += 1
    return n if digits > 0 else -1


def test_a_saved_failure_is_replayed_by_the_next_run_of_its_test() raises:
    """A failure that one run found and saved, the next run of the same
    test (the same database key) replays, with another seed, before it
    generates anything, whatever drives either run: `given_data`, a
    `Session`, `FuzzTarget.fuzz` or `fuzz_all`. The test then fails only
    on the value saved (as if the bug had become rarer), so the run finds
    it only by replaying it. A run under another key replays nothing.
    Once the test passes on it, the next run deletes it."""

    def prop(mut data: ConjectureData) raises:
        var saver = data.draw(integers(0, 3), "saver")
        var replayer = data.draw(integers(0, 3), "replayer")
        var other = data.draw(integers(0, 3), "other")
        # not a boundary value, which the generator might try at once
        var fails_from = 1_000_003 + 7 * data.draw(integers(0, 1 << 30))
        var seed = data.draw(integers(0, 1 << 30), "seed")
        # nothing that raises goes inside the `with`: TemporaryDirectory
        # swallows errors (mojo-bugs/unfiled/tempdir-exit-swallows-errors)
        var first: String
        var again = String()
        var elsewhere = String()
        var fixed = String()
        var kept = -1
        var n: Int
        with TemporaryDirectory(prefix="proptest-contract-") as db:
            first = _replay_run(saver, fails_from, -1, seed, db, "a")
            n = _reported_x(first)
            if n >= 0:
                again = _replay_run(replayer, -1, n, seed + 1, db, "a")
                elsewhere = _replay_run(other, -1, n, seed + 2, db, "b")
                fixed = _replay_run(replayer, -1, -1, seed + 3, db, "a")
                kept = len(ExampleDatabase(db).fetch("a"))
        data.note(String("the first run reported: ", first))
        # every driver finds x >= fails_from at once; the check is on replay
        assume(n >= 0)
        assert_true(
            String("x was ", n, ".") in again,
            String(
                "the next run of the test didn't replay x=",
                n,
                ": ",
                again if again.byte_length() > 0 else "it passed",
            ),
        )
        assert_true(
            elsewhere.byte_length() == 0,
            String("a run under another key failed: ", elsewhere),
        )
        assert_true(
            fixed.byte_length() == 0,
            String("a test that can't fail failed: ", fixed),
        )
        assert_true(
            kept == 0,
            String(kept, " saved failures kept after they passed"),
        )

    given_data(prop, _outer(40))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
