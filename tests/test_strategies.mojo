# Strategies produce values within their bounds: numbers, lists, sets,
# dictionaries, text and binary. Ported in spirit from
# hypothesis/tests/cover/test_simple_*.py, test_numerics.py and
# test_float_nastiness.py. The combinators are in test_combinators.mojo.

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from std.collections import Set, Dict
from std.math import isnan, isinf

from proptest import *


def fast() -> Settings:
    return Settings(database=None, max_examples=200)


def test_integers_respect_bounds() raises:
    def check(t: Tuple[Int, Int, Int]) raises:
        pass

    def prop(lo: Int, width: Int) raises:
        var hi = lo + width

        def inner(x: Int) raises {var lo, var hi}:
            assert_true(
                lo <= x and x <= hi, String(x, " not in [", lo, ", ", hi, "]")
            )

        given(integers(lo, hi), inner, Settings(database=None, max_examples=20))

    given(
        integers(-1000, 1000),
        integers(0, 100),
        prop,
        Settings(database=None, max_examples=20),
    )


def test_integers_full_range_reaches_extremes() raises:
    def big(x: Int) -> Bool:
        return x > (1 << 40)

    def small(x: Int) -> Bool:
        return x < -(1 << 40)

    assert_equal(find(integers(), big), (1 << 40) + 1)
    assert_equal(find(integers(), small), -(1 << 40) - 1)


def test_integers_of_dtypes() raises:
    def p8(x: UInt8) raises:
        pass

    given(integers_of[DType.uint8](), p8, fast())

    def p64(x: UInt64) raises:
        pass

    given(integers_of[DType.uint64](), p64, fast())

    def huge(x: UInt64) -> Bool:
        return x > UInt64(1) << 63

    assert_equal(find(integers_of[DType.uint64](), huge), (UInt64(1) << 63) + 1)

    def neg(x: Int8) -> Bool:
        return x < -100

    assert_equal(find(integers_of[DType.int8](), neg), Int8(-101))


def test_integers_favor_their_bounds() raises:
    # As in Hypothesis, a range with both bounds generates them and their
    # neighbors more often, so a bug just inside a bound is found.
    def below_max(x: Int) raises:
        if x == 99_999:
            fail("max - 1")

    def run() raises:
        given(
            integers(1000, 100_000),
            below_max,
            Settings(database=None, seed=UInt64(1), max_examples=1000),
        )

    var msg = expect_failure(run)
    assert_true("given(99999)" in msg, msg)

    def above_min(x: UInt16) raises:
        if x == 30_001:
            fail("min + 1")

    def run16() raises:
        given(
            integers_of[DType.uint16](UInt16(30_000), UInt16(60_000)),
            above_min,
            Settings(database=None, seed=UInt64(1), max_examples=1000),
        )

    var msg16 = expect_failure(run16)
    assert_true("given(30001)" in msg16, msg16)


def test_invalid_integer_bounds_raise() raises:
    var raised = False
    try:
        _ = integers(10, 0)
    except e:
        raised = "InvalidArgument" in String(e)
    assert_true(raised)


def test_floats_respect_bounds() raises:
    def prop(x: Float64) raises:
        assert_true(x >= -1.5 and x <= 2.5, String(x))

    given(floats(-1.5, 2.5), prop, fast())


def test_floats_without_nan_or_infinity() raises:
    def prop(x: Float64) raises:
        assert_false(isnan(x))
        assert_false(isinf(x))

    given(floats(allow_nan=False, allow_infinity=False), prop, fast())


def test_floats_exclude_bounds() raises:
    def prop(x: Float64) raises:
        assert_true(x > 0.0 and x < 1.0, String(x))

    given(floats(0.0, 1.0, exclude_min=True, exclude_max=True), prop, fast())


def test_floats_find_nan_and_infinity() raises:
    def is_nan(x: Float64) -> Bool:
        return isnan(x)

    assert_true(isnan(find(floats(), is_nan)))

    def is_neg_inf(x: Float64) -> Bool:
        return isinf(x) and x < 0

    assert_true(isinf(find(floats(), is_neg_inf)))


def test_floats_no_subnormals() raises:
    def prop(x: Float64) raises:
        assert_true(
            isnan(x) or x == 0.0 or abs(x) >= 2.2250738585072014e-308, String(x)
        )

    given(floats(allow_subnormal=False), prop, fast())


def test_floats_no_subnormals_with_subnormal_bounds() raises:
    # the bounds are subnormal, so the clamper must not fall back on them
    comptime NORMAL = 2.2250738585072014e-308

    def is_allowed(x: Float64) -> Bool:
        return x == 0.0 or abs(x) >= NORMAL

    for seed in range(50):
        var x = example(
            floats(-1e-310, 1e-310, allow_subnormal=False), UInt64(seed)
        )
        assert_true(x == 0.0, String(x))
        var y = example(
            floats(-1e-310, 1.0, allow_subnormal=False), UInt64(seed)
        )
        assert_true(is_allowed(y) and y <= 1.0, String(y))
        var z = example(
            floats(-1.0, -1e-310, allow_subnormal=False), UInt64(seed)
        )
        assert_true(is_allowed(z) and z >= -1.0 and z < 0, String(z))


def test_floats_no_subnormals_in_a_subnormal_range_raises() raises:
    def raises_invalid(lo: Float64, hi: Float64) -> Bool:
        try:
            _ = floats(lo, hi, allow_subnormal=False)
        except e:
            return String(e).startswith("InvalidArgument")
        return False

    assert_true(raises_invalid(1e-310, 2e-310))
    assert_true(raises_invalid(-2e-310, -1e-310))


def test_floats32() raises:
    def prop(x: Float32) raises:
        assert_true(
            isnan(x) or isinf(x) or abs(Float64(x)) <= 3.4028234663852886e38
        )

    given(floats32(), prop, fast())

    def bounded(x: Float32) raises:
        assert_true(x >= 0 and x <= 1)

    given(floats32(0.0, 1.0), bounded, fast())


comptime _F32_TENTH = 0.10000000149011612
"""`Float32(0.1)`: bounds just past it are not `Float32` values."""


def test_floats32_keeps_to_bounds_that_are_not_float32_values() raises:
    # A draw just inside such a bound used to round to the Float32 outside
    # it, about one draw in fifty
    var lo = _F32_TENTH + 1e-12
    var hi = _F32_TENTH - 1e-12
    var above = floats32(lo, 1.0)
    var below = floats32(0.0, hi)
    for seed in range(2000):
        var x = example(above, UInt64(seed))
        assert_true(Float64(x) >= lo, String(x))
        var y = example(below, UInt64(seed))
        assert_true(Float64(y) <= hi, String(y))


def test_floats32_without_float32_values_in_range_raises() raises:
    var msg = String()
    try:
        _ = floats32(_F32_TENTH + 1e-12, _F32_TENTH + 2e-12)
    except e:
        msg = String(e)
    assert_true("there are no Float32 values" in msg, msg)


def test_floats32_with_float32_bounds_reaches_them() raises:
    def at_top(x: Float32) -> Bool:
        return x == Float32(0.5)

    def at_bottom(x: Float32) -> Bool:
        return x == Float32(-0.25)

    # the inward rounding keeps bounds that are already Float32 values
    assert_equal(find(floats32(-0.25, 0.5), at_top), Float32(0.5))
    assert_equal(find(floats32(-0.25, 0.5), at_bottom), Float32(-0.25))


def test_booleans_both_values() raises:
    def t(b: Bool) -> Bool:
        return b

    assert_equal(find(booleans(), t), True)


def test_just_and_sampled_from() raises:
    def p(x: String) raises:
        assert_equal(x, "hello")

    given(just(String("hello")), p, fast())

    def q(x: Int) raises:
        assert_true(x == 3 or x == 5 or x == 7)

    given(sampled_from([3, 5, 7]), q, fast())

    def big(x: Int) -> Bool:
        return x > 3

    assert_equal(find(sampled_from([3, 5, 7]), big), 5)


def test_lists_sizes() raises:
    def prop(xs: List[Int]) raises:
        assert_true(len(xs) >= 2 and len(xs) <= 5, String(len(xs)))

    given(lists(integers(), min_size=2, max_size=5), prop, fast())


def test_unique_lists_are_unique() raises:
    def prop(xs: List[Int]) raises:
        var s = Set[Int]()
        for x in xs:
            assert_false(x in s, String("duplicate ", x))
            s.add(x)

    given(unique_lists(integers(0, 20)), prop, fast())


def _mod10(x: Int) -> Int:
    return x % 10


def test_unique_lists_by_key() raises:
    def prop(xs: List[Int]) raises:
        var s = Set[Int]()
        for x in xs:
            assert_false(x % 10 in s)
            s.add(x % 10)

    given(unique_lists_by(integers(0, 1000), _mod10), prop, fast())


def test_unique_lists_min_size_satisfiable() raises:
    def prop(xs: List[Int]) raises:
        assert_equal(len(xs), 5)

    given(unique_lists(integers(0, 4), min_size=5, max_size=5), prop, fast())


def test_sets_and_dictionaries() raises:
    def ps(s: Set[Int]) raises:
        assert_true(len(s) <= 4)

    given(sets(integers(0, 100), max_size=4), ps, fast())

    def pd(d: Dict[String, Int]) raises:
        assert_true(len(d) >= 1 and len(d) <= 3)

    given(
        dictionaries(
            text("ab", max_size=3), integers(), min_size=1, max_size=3
        ),
        pd,
        fast(),
    )


def test_text_alphabet_and_size() raises:
    def prop(s: String) raises:
        var n = 0
        for c in s.codepoints():
            assert_true(
                c.to_u32() == UInt32(ord("x")) or c.to_u32() == UInt32(ord("y"))
            )
            n += 1
        assert_true(n >= 1 and n <= 4)

    given(text("xy", min_size=1, max_size=4), prop, fast())


def test_text_is_valid_utf8_unicode() raises:
    def prop(s: String) raises:
        # round-trips through codepoints
        var t = String()
        for c in s.codepoints():
            t += String(c)
        assert_equal(s, t)

    given(text(), prop, fast())


def test_characters_ranges() raises:
    def prop(c: String) raises:
        var n = 0
        for cp in c.codepoints():
            assert_true(cp.to_u32() >= 0x41 and cp.to_u32() <= 0x5A)
            assert_true(cp.to_u32() != UInt32(ord("Q")))
            n += 1
        assert_equal(n, 1)

    given(
        characters(
            min_codepoint=0x41, max_codepoint=0x5A, exclude_characters="Q"
        ),
        prop,
        fast(),
    )

    def ascii_text(s: String) raises:
        for b in s.as_bytes():
            assert_true(b < 128)

    given(text(characters(max_codepoint=127)), ascii_text, fast())


def test_binary_sizes() raises:
    def prop(b: List[UInt8]) raises:
        assert_true(len(b) >= 1 and len(b) <= 8)

    given(binary(min_size=1, max_size=8), prop, fast())

    def nonzero(b: List[UInt8]) -> Bool:
        return len(b) > 0 and b[0] != 0

    assert_equal(find(binary(), nonzero), [UInt8(1)])


def test_binary_draws_boundary_bytes() raises:
    # Uniform bytes would almost never give four 0xFF bytes in a row
    # (2**-32 a time); runs of one boundary byte make it likely.
    def no_ff_run(b: List[UInt8]) raises:
        var run = 0
        for x in b:
            run = run + 1 if x == 0xFF else 0
            if run >= 4:
                fail("four 0xFF bytes")

    def run() raises:
        given(
            binary(),
            no_ff_run,
            Settings(database=None, seed=UInt64(1), max_examples=1000),
        )

    var msg = expect_failure(run)
    assert_true("given([255, 255, 255, 255])" in msg, msg)


def test_example_returns_values() raises:
    for _ in range(10):
        var x = example(integers(0, 5))
        assert_true(x >= 0 and x <= 5)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
