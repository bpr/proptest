# Shrink quality of the passes taken from libhegel (docs/upstream.md, items
# S1-S7; docs/differences-from-hypothesis.md, 2.8): each test finds the
# minimal example satisfying a condition, which Hypothesis's passes alone
# often miss. Split from test_shrink_quality.mojo to keep its compile
# memory down.

from std.testing import TestSuite, assert_equal, assert_true

from proptest import *


# --- deleting whole spans (libhegel's delete_spans, upstream S1) -----------
# Not from Hypothesis, whose deletions are at most 5 choices wide: a list
# element of six integers (seven choices with its continue flag) stays.

comptime Six = Tuple[Int, Int, Int, Int, Int, Int]


def _six() raises -> (
    Tuples6[Integers, Integers, Integers, Integers, Integers, Integers]
):
    return tuples(
        integers(), integers(), integers(), integers(), integers(), integers()
    )


def _seeded(seed: Int) -> Settings:
    return Settings(max_examples=2000, database=None, seed=UInt64(seed))


def test_deletes_list_elements_wider_than_five_choices() raises:
    def last_positive(xs: List[Six]) -> Bool:
        return len(xs) > 0 and xs[len(xs) - 1][0] > 0

    # Seeds 1 and 3 left 4 and 2 elements before span deletion
    for seed in range(5):
        var xs = find(lists(_six()), last_positive, _seeded(seed))
        assert_equal(len(xs), 1, String("seed ", seed))
        assert_equal(xs[0][0], 1)
        assert_equal(xs[0][5], 0)


def _with_length(mut data: ConjectureData) raises -> Tuple[List[Six], Int]:
    var xs = data.draw(lists(_six(), min_size=1))
    var n = data.draw(integers(0, 10))
    return (xs^, n)


def test_deletes_an_element_with_the_length_drawn_after_it() raises:
    # Deleting an element only works with the declared length lowered by
    # one in the same attempt (delete_spans' nudge)
    def big_with_length(v: Tuple[List[Six], Int]) -> Bool:
        if v[1] != len(v[0]):
            return False
        for x in v[0]:
            if x[0] > 100:
                return True
        return False

    for seed in range(5):
        var v = find(composite(_with_length), big_with_length, _seeded(seed))
        assert_equal(len(v[0]), 1, String("seed ", seed))
        assert_equal(v[0][0][0], 101)
        assert_equal(v[1], 1)


# --- making a choice less simple to shorten (libhegel's
# try_shortening_via_increment, upstream S2) ---------------------------------
# Seeds 5 and 18 (one_of) and 6 and 11 (the gate) shrank to the longer
# shape before this pass.

comptime _RESHAPE_SEEDS: List[Int] = [5, 6, 11, 18]


def _pair_sum(t: Tuple[Int, Int]) -> Tuple[Int, Int]:
    return (t[0] + t[1], 0)


def _single(x: Int) -> Tuple[Int, Int]:
    return (x, 1)


def _at_least_ten(v: Tuple[Int, Int]) -> Bool:
    return v[0] >= 10


def test_switches_to_a_later_shorter_one_of_branch() raises:
    # [0, 0, 10] (the pair) is only reachable as [1, 10] (the single
    # integer) by raising the selector and deleting the stale 0
    for seed in materialize[_RESHAPE_SEEDS]():
        var st = one_of(
            map(tuples(integers(0, 1000), integers(0, 1000)), _pair_sum),
            map(integers(0, 1000), _single),
        )
        var v = find(st, _at_least_ten, _seeded(seed))
        assert_equal(v[1], 1, String("seed ", seed))
        assert_equal(v[0], 10)


def _gated(mut data: ConjectureData) raises -> Tuple[Int, Int]:
    # below 50, the gate makes the test draw a list before the value
    var gate = data.draw(integers(0, 99))
    if gate < 50:
        _ = data.draw(lists(integers(0, 1000), min_size=2, max_size=2))
    return (data.draw(integers(0, 1000)), gate)


def test_raises_a_gate_past_its_threshold_to_skip_draws() raises:
    for seed in materialize[_RESHAPE_SEEDS]():
        var v = find(composite(_gated), _at_least_ten, _seeded(seed))
        assert_equal(v[1], 50, String("seed ", seed))
        assert_equal(v[0], 10)


# --- integers among sparse multiples (libhegel's division moves, upstream
# S3) -------------------------------------------------------------------------
# Before, most seeds stopped at a larger multiple (18, 78, 15,625,000...).


def test_minimize_to_the_first_multiple_of_six() raises:
    def mult6(x: Int) -> Bool:
        return x > 0 and x % 6 == 0

    for seed in range(5):
        assert_equal(find(integers(0, 100), mult6, _seeded(seed)), 6)


def test_minimize_to_the_first_multiple_of_a_thousand() raises:
    def mult1000(x: Int) -> Bool:
        return x > 0 and x % 1000 == 0

    for seed in range(5):
        var x = find(integers(0, 1_000_000_000), mult1000, _seeded(seed))
        assert_equal(x, 1000)


# --- lowering one choice while raising a nearby one (libhegel's
# lower_and_bump, upstream S5) ------------------------------------------------
# Before, every seed stopped with a between 2 and 28.


def _factors(mut data: ConjectureData) raises -> Tuple[Int, Int]:
    var a = data.draw(integers(0, 1000))
    var k = data.draw(integers(0, 1000))
    return (a, k)


def _factors_apart(mut data: ConjectureData) raises -> Tuple[Int, Int]:
    var a = data.draw(integers(0, 1000))
    _ = data.draw(booleans())
    var k = data.draw(integers(0, 1000))
    return (a, k)


def _product_at_least_1000(v: Tuple[Int, Int]) -> Bool:
    return v[0] * v[1] >= 1000


def test_minimize_a_product_over_a_threshold() raises:
    for seed in range(5):
        var v = find(composite(_factors), _product_at_least_1000, _seeded(seed))
        assert_equal(v[0], 1, String("seed ", seed))
        assert_equal(v[1], 1000)


def test_minimize_a_product_with_a_choice_between() raises:
    for seed in range(5):
        var v = find(
            composite(_factors_apart), _product_at_least_1000, _seeded(seed)
        )
        assert_equal(v[0], 1, String("seed ", seed))
        assert_equal(v[1], 1000)


# --- switching branch when the new one needs other values (libhegel's
# mutate_and_shrink, upstream S6) ---------------------------------------------
# Before, 14 of seeds 0-19 stopped at (3, 0): lowering k replays x under the
# wider bounds, where it passes, and no pass changes both at once.


def _branchy(mut data: ConjectureData) raises -> Tuple[Int, Int]:
    var k = data.draw(integers(0, 3))
    var x: Int
    if k == 3:
        x = data.draw(integers(0, 10))
    else:
        x = data.draw(integers(0, 1000))
    return (k, x)


def _last_branch_or_large(v: Tuple[Int, Int]) -> Bool:
    return v[0] == 3 or v[1] >= 500


def test_minimize_by_switching_to_a_branch_that_needs_other_values() raises:
    for seed in range(10):
        var v = find(composite(_branchy), _last_branch_or_large, _seeded(seed))
        assert_equal(v[0], 0, String("seed ", seed))
        assert_equal(v[1], 500)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
