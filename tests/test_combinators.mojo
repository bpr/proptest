# The combinators: map, filter, flatmap, composite, tuples, one_of,
# optionals, permutations, recursive, shared. Ported in spirit from
# hypothesis/tests/cover/test_simple_*.py and test_recursive.py.
# (Split from test_strategies.mojo to keep each file's compile small.)

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from std.collections import Set, Dict

from proptest import *


def fast() -> Settings:
    return Settings(database=None, max_examples=200)


def _double(x: Int) -> Int:
    return x * 2


def _is_odd(x: Int) -> Bool:
    return x % 2 == 1


def test_map_and_filter() raises:
    def even(x: Int) raises:
        assert_equal(x % 2, 0)

    given(map(integers(-100, 100), _double), even, fast())

    def odd(x: Int) raises:
        assert_equal(x % 2, 1)

    given(filter(integers(0, 100), _is_odd), odd, fast())


def test_map_with_closure_and_lambda() raises:
    var offset = 1000

    def shift(x: Int) {var offset} -> Int:
        return x + offset

    def above(x: Int) raises:
        assert_true(x >= 1000)

    given(map(integers(0, 10), shift), above, fast())
    given(
        map(integers(0, 10), lambda (x: Int) {} -> Int: x + 1000), above, fast()
    )


def _upto(n: Int) raises -> Lists[Integers]:
    return lists(integers(0, n), max_size=5)


def test_flatmap() raises:
    def prop(xs: List[Int]) raises:
        pass

    given(flatmap(integers(0, 10), _upto), prop, fast())


def _sorted_pair(mut data: ConjectureData) raises -> Tuple[Int, Int]:
    var a = data.draw(integers(0, 100))
    var b = data.draw(integers(a, 100))
    return (a, b)


def test_composite() raises:
    def prop(t: Tuple[Int, Int]) raises:
        assert_true(t[0] <= t[1])

    given(composite(_sorted_pair), prop, fast())

    def far(t: Tuple[Int, Int]) -> Bool:
        return t[1] - t[0] >= 10

    var t = find(composite(_sorted_pair), far)
    assert_equal(t[0], 0)
    assert_equal(t[1], 10)


def test_tuples() raises:
    def p2(t: Tuple[Int, Bool]) raises:
        assert_true(t[0] >= 0 and t[0] <= 3)

    given(tuples(integers(0, 3), booleans()), p2, fast())

    def p4(t: Tuple[Int, Int, Int, Int]) raises:
        assert_true(t[3] == 7)

    given(tuples(integers(), integers(), integers(), just(7)), p4, fast())


def test_one_of_and_boxed() raises:
    def prop(x: Int) raises:
        assert_true((x >= 0 and x <= 20) or (x >= 100 and x <= 110) or x == -1)

    given(one_of(integers(0, 10), integers(100, 110), just(-1)), prop, fast())
    var strategies: List[BoxedStrategy[Int]] = [
        boxed(integers(0, 10)),
        boxed(map(integers(0, 10), _double)),
    ]
    given(one_of(strategies^), prop, fast())


def test_one_of_is_unboxed_and_takes_up_to_six() raises:
    # a capturing lambda makes `map` non-copyable; unboxed one_of doesn't care
    var offset = 1000
    var shifted = map(
        integers(0, 5), lambda (x: Int) {offset} -> Int: x + offset
    )
    var s = one_of(just(0), just(1), just(2), just(3), just(4), shifted^)

    def at_least_five(x: Int) -> Bool:
        return x >= 5

    assert_equal(find(s, at_least_five), 1000)

    def anything(x: Int) -> Bool:
        return True

    # shrinks towards the first alternative
    assert_equal(find(one_of(integers(10, 20), integers(0, 5)), anything), 10)


def test_one_of_weights() raises:
    var s = one_of(just(0), just(1), just(2), weights=[1, 8, 1])
    var counts: List[Int] = [0, 0, 0]
    for _ in range(1000):
        counts[example(s)] += 1
    assert_true(counts[1] > 650 and counts[1] < 950, String(counts))
    assert_true(counts[0] > 0 and counts[2] > 0, String(counts))

    def anything(x: Int) -> Bool:
        return True

    # weights don't change the shrink order
    assert_equal(find(s, anything), 0)

    var boxes: List[BoxedStrategy[Int]] = [boxed(just(0)), boxed(just(1))]
    var w = one_of(boxes^, weights=[1, 19])
    var ones = 0
    for _ in range(500):
        ones += example(w)
    assert_true(ones > 400, String(ones))

    var msg = String()
    try:
        _ = one_of(just(0), just(1), weights=[1])
    except e:
        msg = String(e)
    assert_true("2 strategies" in msg, msg)
    msg = String()
    try:
        _ = one_of(just(0), just(1), weights=[1, 0])
    except e:
        msg = String(e)
    assert_true("positive" in msg, msg)


def test_optionals() raises:
    def some(x: Optional[Int]) -> Bool:
        return Bool(x)

    var x = find(optionals(integers(5, 10)), some)
    assert_equal(x.value(), 5)

    def none(x: Optional[Int]) -> Bool:
        return True

    assert_false(Bool(find(optionals(integers()), none)))


def test_permutations() raises:
    def prop(xs: List[Int]) raises:
        var s = Set[Int]()
        for x in xs:
            s.add(x)
        assert_equal(len(xs), 5)
        assert_equal(len(s), 5)

    given(permutations([1, 2, 3, 4, 5]), prop, fast())

    def anything(xs: List[Int]) -> Bool:
        return True

    assert_equal(find(permutations([1, 2, 3]), anything), [1, 2, 3])


def _leaf(x: Int) -> String:
    return String(x)


def _node(children: List[String]) -> String:
    var s = String("[")
    for i in range(len(children)):
        if i > 0:
            s += ", "
        s += children[i]
    return s + "]"


def _depth(s: String) -> Int:
    var d = 0
    var best = 0
    for b in s.as_bytes():
        if b == UInt8(ord("[")):
            d += 1
            best = max(best, d)
        elif b == UInt8(ord("]")):
            d -= 1
    return best


def _extend(s: BoxedStrategy[String]) raises -> BoxedStrategy[String]:
    return boxed(map(lists(s.copy(), max_size=3), _node))


def test_recursive() raises:
    """Nested lists of small integers (Hypothesis's canonical recursive()
    example), rendered as strings since Mojo structs can't hold a List of
    themselves."""
    var trees = recursive(map(integers(0, 9), _leaf), _extend, max_leaves=10)

    def prop(t: String) raises:
        assert_true(t.byte_length() >= 1)

    given(trees.copy(), prop, fast())

    def deep(t: String) -> Bool:
        return _depth(t) >= 3

    assert_equal(find(trees, deep), "[[[]]]")


def _leaves(s: String) -> Int:
    var n = 0
    for b in s.as_bytes():
        if b >= UInt8(ord("0")) and b <= UInt8(ord("9")):
            n += 1
    return n


def test_recursive_keeps_within_its_leaf_bounds() raises:
    # as in Hypothesis, a draw outside the bounds is retried
    var trees = recursive(
        map(integers(0, 9), _leaf), _extend, min_leaves=2, max_leaves=4
    )

    def prop(t: String) raises:
        var n = _leaves(t)
        assert_true(n >= 2 and n <= 4, t)

    given(trees.copy(), prop, fast())

    def most(t: String) -> Bool:
        return _leaves(t) >= 4

    assert_equal(_leaves(find(trees, most)), 4)


def _recursive_error(min_leaves: Optional[Int], max_leaves: Int) -> String:
    try:
        _ = recursive(
            map(integers(0, 9), _leaf),
            _extend,
            min_leaves=min_leaves,
            max_leaves=max_leaves,
        )
    except e:
        return String(e)
    return String()


def test_recursive_checks_its_leaf_bounds() raises:
    assert_true(
        "max_leaves=0 must be greater than zero" in _recursive_error(None, 0)
    )
    assert_true(
        "min_leaves=0 must be greater than zero" in _recursive_error(0, 5)
    )
    assert_true(
        "min_leaves=6 must be less than or equal to max_leaves=5"
        in _recursive_error(6, 5)
    )
    assert_equal(_recursive_error(5, 5), "")


@fieldwise_init
struct Point(Copyable, Writable):
    var x: Int
    var y: Int


struct Points(Copyable, Strategy):
    """The custom strategy from the README."""

    comptime Value = Point

    def __init__(out self):
        pass

    def do_draw(self, mut data: ConjectureData) raises -> Point:
        return Point(data.draw(integers(0, 100)), data.draw(integers(0, 100)))


def test_custom_strategy() raises:
    def far(p: Point) -> Bool:
        return p.x + p.y > 150

    var p = find(Points(), far)
    assert_equal(p.x + p.y, 151)
    var ps = find(
        lists(Points(), min_size=2), lambda (ps: List[Point]) {} -> Bool: True
    )
    assert_equal(len(ps), 2)


def test_shared_values_are_shared() raises:
    var x = shared(integers(0, 1000))

    def prop(t: Tuple[Int, Int, Int]) raises:
        assert_equal(t[0], t[1])

    given(tuples(x.copy(), x.copy(), integers()), prop, fast())

    # different keys draw independently
    def differ(t: Tuple[Int, Int]) -> Bool:
        return t[0] != t[1]

    var t = find(
        tuples(shared(integers(0, 9), "a"), shared(integers(0, 9), "b")), differ
    )
    assert_equal(t[0] + t[1], 1)

    # the same explicit key shares across different strategies
    def same_key(t: Tuple[Int, Int]) raises:
        assert_equal(t[0], t[1])

    given(
        tuples(shared(integers(0, 9), "k"), shared(integers(0, 9), "k")),
        same_key,
        fast(),
    )


def test_tuples_of_five_and_six() raises:
    def p5(t: Tuple[Int, Int, Int, Int, Bool]) raises:
        assert_true(t[0] >= 0 and t[3] <= 3)

    given(
        tuples(
            integers(0, 3),
            integers(0, 3),
            integers(0, 3),
            integers(0, 3),
            booleans(),
        ),
        p5,
        fast(),
    )

    def big(t: Tuple[Int, Int, Int, Int, Int, Int]) -> Bool:
        return t[5] > 2

    var t = find(
        tuples(
            integers(),
            integers(),
            integers(),
            integers(),
            integers(),
            integers(),
        ),
        big,
    )
    assert_equal(t[0], 0)
    assert_equal(t[5], 3)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
