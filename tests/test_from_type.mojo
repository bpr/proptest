# from_type and check: strategies inferred from types. Ported in spirit from
# hypothesis/tests/cover/test_lookup.py.
# (Split from test_strategies.mojo to keep each file's compile small.)

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from std.collections import Set, Dict

from proptest import *


def fast() -> Settings:
    return Settings(database=None, max_examples=200)


# --- from_type (hypothesis/tests/cover/test_lookup.py, in spirit) ---


@fieldwise_init
struct Pixel(Copyable, Writable):
    var x: UInt16
    var y: UInt16
    var lit: Bool
    var name: String

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "Pixel(",
            self.x,
            ", ",
            self.y,
            ", ",
            self.lit,
            ", ",
            repr(self.name),
            ")",
        )


@fieldwise_init
struct Range(Arbitrary, Copyable, Writable):
    var lo: Int
    var hi: Int

    @staticmethod
    def arbitrary(mut data: ConjectureData) raises -> Self:
        var lo = data.draw(integers(-100, 100))
        return Self(lo, data.draw(integers(lo, 100)))

    def write_to(self, mut writer: Some[Writer]):
        writer.write("Range(", self.lo, ", ", self.hi, ")")


@fieldwise_init
struct Sprite(Copyable, Writable):
    var at: Pixel
    var extent: Range
    var tags: List[String]
    var layer: Optional[Int8]
    var colors: Set[UInt8]

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "Sprite(",
            self.at,
            ", ",
            self.extent,
            ", ",
            len(self.tags),
            " tags)",
        )


def test_from_type_scalars() raises:
    def p(x: Int, y: UInt8, z: Float64, b: Bool, s: String) raises:
        pass

    given(
        from_type[Int](),
        from_type[UInt8](),
        from_type[Float64](),
        from_type[Bool](),
        from_type[String](),
        p,
        fast(),
    )

    def big(x: UInt16) -> Bool:
        return x > 60000

    assert_equal(find(from_type[UInt16](), big), UInt16(60001))


def test_from_type_containers() raises:
    def p(
        xs: List[Int], o: Optional[String], s: Set[Int64], d: Dict[String, Bool]
    ) raises:
        pass

    given(
        from_type[List[Int]](),
        from_type[Optional[String]](),
        from_type[Set[Int64]](),
        from_type[Dict[String, Bool]](),
        p,
        fast(),
    )


def test_from_type_nested_containers_and_tuples() raises:
    def p(
        a: List[List[Int]],
        b: Optional[List[String]],
        c: Dict[String, List[Bool]],
        d: Tuple[Int, String],
        e: List[Tuple[UInt8, Bool]],
        f: Tuple[Int, Float64, Bool],
    ) raises:
        pass

    given(
        from_type[List[List[Int]]](),
        from_type[Optional[List[String]]](),
        from_type[Dict[String, List[Bool]]](),
        from_type[Tuple[Int, String]](),
        from_type[List[Tuple[UInt8, Bool]]](),
        from_type[Tuple[Int, Float64, Bool]](),
        p,
        fast(),
    )

    def nested(xs: List[List[Int]]) -> Bool:
        return len(xs) >= 2 and len(xs[1]) >= 1

    assert_equal(find(from_type[List[List[Int]]](), nested), [[], [0]])


def test_from_type_any_depth_and_arity() raises:
    def p(
        a: Dict[Int8, List[Optional[Tuple[Bool, String]]]],
        b: List[List[List[UInt16]]],
        c: Tuple[Int],
        d: Tuple[Int, Bool, String, Float32, UInt8, List[Int]],
        e: Set[Tuple[Int, Bool]],
        f: Optional[Optional[Int64]],
    ) raises:
        pass

    check(p, fast())

    def deep(xs: List[List[List[UInt16]]]) -> Bool:
        return len(xs) >= 1 and len(xs[0]) >= 1 and len(xs[0][0]) >= 2

    assert_equal(find(from_type[List[List[List[UInt16]]]](), deep), [[[0, 0]]])

    def keyed(d: Dict[Int8, Bool]) -> Bool:
        return len(d) >= 2

    var d = find(from_type[Dict[Int8, Bool]](), keyed)
    assert_equal(len(d), 2)


def test_from_type_structs_and_arbitrary() raises:
    def p(s: Sprite) raises:
        assert_true(s.extent.lo <= s.extent.hi)

    given(from_type[Sprite](), p, fast())

    def interesting(s: Sprite) -> Bool:
        return (
            s.at.x > 100 and len(s.tags) > 1 and s.extent.hi - s.extent.lo > 5
        )

    var s = find(from_type[Sprite](), interesting)
    assert_equal(s.at.x, 101)
    assert_equal(s.at.y, 0)
    assert_equal(len(s.tags), 2)
    assert_equal(s.extent.lo, 0)
    assert_equal(s.extent.hi, 6)
    assert_false(Bool(s.layer))
    assert_equal(len(s.colors), 0)


def test_check_infers_strategies_from_parameter_types() raises:
    var calls = 0

    def one(xs: List[Int]) raises {mut calls}:
        calls += 1
        var ys = xs.copy()
        ys.reverse()
        ys.reverse()
        assert_equal(xs, ys)

    check(one, fast())
    assert_true(calls > 0)

    def two(s: Sprite, n: UInt8) raises:
        assert_true(s.extent.lo <= s.extent.hi)
        assert_true(Int(n) <= 255)

    check(two, fast())

    def six(
        a: Int, b: Bool, c: String, d: Float64, e: Int8, f: List[Int]
    ) raises:
        pass

    check(six, fast())

    def bool_prop(a: Int, b: Int) raises -> Bool:
        return a + b == b + a

    check(bool_prop, fast())


def test_check_reports_shrunk_failures() raises:
    def raising(a: Int, b: Int) raises:
        if a >= 1000:
            fail("too big")

    var msg = String()
    try:
        check(raising, fast())
    except e:
        msg = String(e)
    assert_true("given(\n        1000," in msg, msg)
    assert_true("too big" in msg, msg)
    assert_true("test_from_type.mojo" in msg, msg)

    def returns_false(xs: List[UInt8]) raises -> Bool:
        return len(xs) < 3

    msg = String()
    try:
        check(returns_false, fast())
    except e:
        msg = String(e)
    assert_true("given([0, 0, 0])" in msg, msg)
    assert_true("returned False" in msg, msg)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
