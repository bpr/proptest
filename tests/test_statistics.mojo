# Run statistics: events, tables, measurements and coverage requirements
# (Hypothesis's statistics; QuickCheck's tabulate, cover and checkCoverage;
# PropEr's measure).

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from std.math import abs

from proptest import *
from proptest.internal.floats import float_nan
from proptest.internal.statistics import (
    inverse_normal_cdf,
    wilson,
    MAX_MEASURE_SAMPLES,
    _number,
)


def fast() -> Settings:
    return Settings(database=None, max_examples=200)


def test_wilson_interval() raises:
    assert_true(abs(inverse_normal_cdf(0.975) - 1.959964) < 1e-5)
    assert_true(abs(inverse_normal_cdf(0.5)) < 1e-9)
    # 50 of 100 at 95%: about [0.404, 0.596]
    var z = inverse_normal_cdf(0.975)
    assert_true(abs(wilson(50, 100, -z) - 0.4038) < 1e-3)
    assert_true(abs(wilson(50, 100, z) - 0.5962) < 1e-3)


def test_statistics_count_events_tables_and_coverage() raises:
    def test(mut data: ConjectureData) raises:
        var x = data.draw(integers(0, 999)) % 10
        if x < 5:
            data.event("small")
            data.event("small")  # counted once per test case
        data.tabulate("parity", "even" if x % 2 == 0 else "odd")
        data.cover(10, x == 9, "nine")
        if x == 7:
            assume(False)

    var report = run_test(test, fast(), "stats")
    ref st = report.statistics
    # the generate phase only (not the simplest example run before it)
    assert_true(st.valid <= report.valid and st.valid >= report.valid - 2)
    assert_true(st.valid >= 190 and st.invalid > 0, String(st))
    var small = st.events["small"]
    assert_true(small > st.cases // 4 and small < st.cases, String(st))
    var t = st.tables["parity"].copy()
    assert_equal(t["even"] + t["odd"], st.valid)
    assert_equal(st.cover_required["nine"], 10.0)
    assert_true(st.cover_hits["nine"] > 0, String(st))
    var text = String(st)
    assert_true("Events:" in text and ", small" in text, text)
    assert_true("parity (" in text, text)
    assert_true("nine (required 10.0%)" in text, text)


def test_check_coverage_passes_when_covered() raises:
    def prop(xs: List[Int]) raises:
        pass

    var long_lists = cover(
        lists(integers()),
        10,
        "long",
        lambda (xs: List[Int]) -> Bool: len(xs) >= 3,
    )
    given(
        long_lists,
        prop,
        Settings(database=None, check_coverage=Confidence()),
    )


def test_check_coverage_fails_when_not_covered() raises:
    def prop(x: Int) raises:
        pass

    var s = cover(
        integers(0, 100), 50, "above 90", lambda (x: Int) -> Bool: x > 90
    )
    var msg = String()
    try:
        given(s, prop, Settings(database=None, check_coverage=Confidence()))
    except e:
        msg = String(e)
    assert_true("Insufficient coverage" in msg, msg)
    assert_true("above 90" in msg and "but expected 50.0%" in msg, msg)


def test_unchecked_coverage_only_warns() raises:
    def prop(x: Int) raises:
        pass

    var s = cover(
        integers(0, 100), 50, "above 90", lambda (x: Int) -> Bool: x > 90
    )
    given(s, prop, Settings(database=None, verbosity=Verbosity.quiet))


def test_check_coverage_generates_past_max_examples() raises:
    # with near-certainty demanded, 100 examples can't settle a 10%
    # requirement that holds about a fifth of the time
    def test(mut data: ConjectureData) raises:
        var a = data.draw(booleans())
        var b = data.draw(booleans())
        _ = data.draw(integers())  # so the search space can't run out
        data.cover(10, a and b, "both")

    var report = run_test(
        test,
        Settings(
            database=None,
            max_examples=100,
            check_coverage=Confidence(certainty=1e100),
        ),
        "coverage",
    )
    assert_equal(report.coverage_error, "")
    assert_true(report.statistics.valid > 100, String(report.statistics))
    # not "max_examples", which the run went past
    assert_equal(report.exit_reason, "check_coverage reached a verdict")


def test_tabulate_strategy() raises:
    def test(mut data: ConjectureData) raises:
        _ = data.draw(
            tabulate(
                lists(booleans()),
                "length",
                lambda (xs: List[Bool]) -> String: String(len(xs)),
            )
        )

    var report = run_test(test, fast(), "tabulate")
    var t = report.statistics.tables["length"].copy()
    assert_true(len(t) > 3, String(report.statistics))


def test_measure_summarizes_the_numbers() raises:
    def test(mut data: ConjectureData) raises:
        var x = data.draw(integers(0, 100))
        data.measure("x", Float64(x))
        data.measure("twice", Float64(x))
        data.measure("twice", Float64(x))
        if x == 50:
            assume(False)

    var report = run_test(test, fast(), "measure")
    ref st = report.statistics
    var x = st.measures["x"].copy()
    # passing test cases only, one number per call
    assert_equal(x.count, st.valid)
    assert_equal(st.measures["twice"].count, 2 * st.valid)
    assert_true(x.min >= 0 and x.max <= 100, String(st))
    assert_true(x.min < 10 and x.max > 90, String(st))
    assert_true(x.min <= x.quantile(0.5) <= x.quantile(0.9) <= x.max)
    assert_true(abs(x.mean() * Float64(x.count) - x.sum) < 1e-6)
    var text = String(st)
    assert_true(String("  - x (", st.valid, " values): min ") in text, text)
    assert_true(", 90th percentile " in text, text)


def test_measure_quantiles_and_nan() raises:
    var m = Measure()
    for x in [4.0, 1.0, 3.0, 2.0, 5.0]:
        m.add(x)
    m.add(float_nan())
    assert_equal(m.count, 5)
    assert_equal(m.nan, 1)
    assert_equal(m.quantile(0.5), 3.0)
    assert_true(abs(m.quantile(0.9) - 4.6) < 1e-12)  # interpolated
    assert_equal(m.mean(), 3.0)
    assert_equal(
        String(m),
        "min 1, median 3, mean 3, 90th percentile 4.6, max 5, and 1 NaN",
    )


def test_measure_keeps_a_bounded_uniform_sample() raises:
    var m = Measure()
    var n = 5 * MAX_MEASURE_SAMPLES
    for i in range(n):
        m.add(Float64(i))
    assert_equal(m.count, n)
    assert_equal(len(m.samples), MAX_MEASURE_SAMPLES)
    assert_equal(m.min, 0.0)
    assert_equal(m.max, Float64(n - 1))
    # the sample's median is near the true one
    var median = m.quantile(0.5)
    assert_true(abs(median - Float64(n) / 2) < Float64(n) / 50, String(m))
    # merging weighs each side by its count
    var small = Measure()
    for _ in range(n // 4):
        small.add(-1.0)
    m.merge(small)
    assert_equal(m.count, n + n // 4)
    assert_equal(len(m.samples), MAX_MEASURE_SAMPLES)
    var negative = 0
    for x in m.samples:
        if x < 0:
            negative += 1
    assert_equal(negative, MAX_MEASURE_SAMPLES // 5)


def test_number_format() raises:
    assert_equal(_number(3.0), "3")
    assert_equal(_number(-12.0), "-12")
    assert_equal(_number(2.5), "2.5")
    assert_equal(_number(3.14159), "3.142")
    assert_equal(_number(1234.5678), "1235")
    assert_equal(_number(0.0012345), "0.001235")
    assert_equal(_number(-0.5), "-0.5")
    assert_equal(_number(0.0), "0")


def test_measure_in_forked_test_cases() raises:
    def test(mut data: ConjectureData) raises:
        var x = data.draw(integers(0, 9))
        data.measure("x", Float64(x) / 4)

    var settings = Settings(database=None, max_examples=30, fork=True)
    var report = run_test(test, settings, "fork")
    ref m = report.statistics.measures["x"]
    assert_equal(m.count, report.statistics.valid)
    # the values come through the child's log intact; 0 is missing, as
    # the simplest example runs before the generate phase
    assert_true(m.count >= 5, String(m))
    for x in m.samples:
        assert_true(
            0.25 <= x <= 2.25 and Float64(Int(x * 4)) == x * 4, String(m)
        )


def test_measure_strategy() raises:
    def test(mut data: ConjectureData) raises:
        _ = data.draw(
            measure(
                lists(booleans()),
                "length",
                lambda (xs: List[Bool]) -> Float64: Float64(len(xs)),
            )
        )

    var report = run_test(test, fast(), "measure")
    ref m = report.statistics.measures["length"]
    assert_true(m.count > 100 and m.max > 3, String(report.statistics))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
