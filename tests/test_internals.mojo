# The internal machinery, mostly tested with proptest itself. Ported in
# spirit from hypothesis/tests/conjecture/test_choice.py, test_float_encoding.py,
# test_intervalset.py, test_shrinker.py and the shrinking/ tests.

from std.testing import TestSuite, assert_equal, assert_true, assert_false
from std.memory import ArcPointer
from std.math import isnan, floor
from std.os import getenv, setenv, unsetenv

from proptest import *
from proptest.settings import is_in_ci
from proptest.internal.choice import (
    ChoiceValue,
    Constraints,
    integer_index,
    integer_from_index,
    choice_permitted,
    choice_simplest,
    choice_compare,
    choice_from_index,
    zigzag_index,
    zigzag_value,
)
from proptest.internal.floats import (
    float_to_lex,
    lex_to_float,
    next_up,
    next_down,
    float_to_int,
)
from proptest.internal.intervals import IntervalSet, codepoints_to_string
from proptest.internal.shrinking import (
    find_integer,
    shrink_integer,
    shrink_float,
    shrink_collection,
    shrink_ordering,
)
from proptest.database import (
    choices_to_string,
    choices_from_string,
    ExampleDatabase,
    encode_blob,
    decode_blob,
)
from proptest.internal.shrinker import _simpler_case_chars, Shrinker
from std.time import perf_counter_ns
from proptest.internal.decomposition import Decompositions
from proptest.internal.charmap import (
    category_intervals,
    as_general_categories,
    all_categories,
)
from proptest.internal.pareto import (
    ParetoFront,
    dominance,
    LEFT_DOMINATES,
    RIGHT_DOMINATES,
    NO_DOMINANCE,
    EQUAL,
)
from proptest.internal.data import ConjectureResult, Result
from proptest.internal.choice import ChoiceNode
from proptest.internal.random import Random
from proptest.internal.datatree import DataTree
from proptest.internal.provider import Constants, Provider
from proptest.internal.engine import ConjectureRunner, CACHE_CHOICES


def settings() -> Settings:
    return Settings(database=None, max_examples=300)


# --- choice indices -------------------------------------------------------------


def test_bounded_integer_index_order_matches_hypothesis() raises:
    # range [-2, 5], shrink_towards 2: 2 3 1 4 0 5 -1 -2
    var c = Constraints.integer(Int128(-2), Int128(5), 2)
    var expected: List[Int] = [2, 3, 1, 4, 0, 5, -1, -2]
    for i in range(8):
        assert_equal(Int(integer_from_index(UInt128(i), c)), expected[i])


def test_integer_index_roundtrip() raises:
    def prop(lo: Int, width: Int, offset: Int, towards: Int) raises:
        var hi = lo + width
        var v = lo + offset % (width + 1)
        var c = Constraints.integer(Int128(lo), Int128(hi), Int128(towards))
        var i = integer_index(Int128(v), c)
        assert_true(i <= UInt128(width), "index out of range")
        assert_equal(Int(integer_from_index(i, c)), v)

    given(
        integers(-1000, 1000),
        integers(0, 1000),
        integers(0, 10**6),
        integers(-2000, 2000),
        prop,
        settings(),
    )


def test_semibounded_and_unbounded_roundtrip() raises:
    def prop(v: Int, bound: Int) raises:
        var below = Constraints.integer(Int128(min(v, bound)), None)
        var above = Constraints.integer(None, Int128(max(v, bound)))
        var free = Constraints.integer()
        for c in [below.copy(), above.copy(), free.copy()]:
            assert_equal(
                Int(integer_from_index(integer_index(Int128(v), c), c)), v
            )

    given(integers(-(1 << 60), 1 << 60), integers(-100, 100), prop, settings())


def test_zigzag() raises:
    def prop(v: Int, s: Int) raises:
        assert_equal(
            Int(zigzag_value(zigzag_index(Int128(v), Int128(s)), Int128(s))), v
        )

    given(
        integers(-(1 << 60), 1 << 60), integers(-1000, 1000), prop, settings()
    )


def test_simplest_choice_is_permitted() raises:
    def prop(lo: Int, width: Int) raises:
        var c = Constraints.integer(Int128(lo), Int128(lo + width))
        var s = choice_simplest(c)
        assert_true(choice_permitted(s, c))
        if lo <= 0 and lo + width >= 0:
            assert_equal(Int(s.i), 0)

    given(integers(-100, 100), integers(0, 100), prop, settings())


def test_string_choice_from_index() raises:
    var c = Constraints.string(ArcPointer(IntervalSet.from_string("ab")), 0, 3)
    # "" then single characters, then pairs, in shrink order
    assert_equal(codepoints_to_string(choice_from_index(0, c).seq), "")
    assert_equal(codepoints_to_string(choice_from_index(1, c).seq), "a")
    assert_equal(codepoints_to_string(choice_from_index(2, c).seq), "b")
    assert_equal(codepoints_to_string(choice_from_index(3, c).seq), "aa")


# --- floats -----------------------------------------------------------------------


def test_float_lex_roundtrip() raises:
    def prop(x: Float64) raises:
        var f = abs(x)
        if isnan(f):
            return
        assert_equal(
            float_to_int(lex_to_float(float_to_lex(f))), float_to_int(f)
        )

    given(floats(), prop, settings())


def test_integral_floats_are_simpler_than_fractional() raises:
    def prop(n: Int, frac: Float64) raises:
        var whole = Float64(n)
        var fractional = Float64(n) + frac
        # for large n the sum can round back to an integer
        assume(fractional != floor(fractional))
        assert_true(float_to_lex(whole) < float_to_lex(fractional))

    given(integers(0, 1 << 50), floats(0.01, 0.99), prop, settings())


def test_floats_order_integers_by_value() raises:
    def prop(a: Int, b: Int) raises:
        if a < b:
            assert_true(float_to_lex(Float64(a)) < float_to_lex(Float64(b)))

    given(integers(0, 1 << 52), integers(0, 1 << 52), prop, settings())


def test_next_up_down() raises:
    def prop(x: Float64) raises:
        assert_true(next_up(x) > x)
        assert_true(next_down(x) < x)
        assert_equal(next_down(next_up(x)), x)

    given(floats(-1e300, 1e300), prop, settings())


# --- intervals --------------------------------------------------------------------


def test_interval_shrink_order_roundtrip() raises:
    var s = IntervalSet.default_text()

    def prop(i: Int) raises {s}:
        var c = s.char_in_shrink_order(i)
        assert_equal(s.index_from_char_in_shrink_order(c), i)

    given(integers(0, len(s) - 1), prop, settings())


def test_interval_shrink_order_starts_with_digits() raises:
    var s = IntervalSet.default_text()
    assert_equal(Int(s.char_in_shrink_order(0)), ord("0"))
    assert_equal(Int(s.char_in_shrink_order(1)), ord("1"))
    assert_equal(Int(s.char_in_shrink_order(10)), ord(":"))


def test_interval_set_operations() raises:
    var a = IntervalSet.range(0, 100)
    var b = IntervalSet.range(50, 150)
    assert_equal(len(a.union(b)), 151)
    assert_equal(len(a.intersection(b)), 51)
    assert_equal(len(a.difference(b)), 50)
    assert_true(UInt32(75) in a.intersection(b))
    assert_false(UInt32(75) in a.difference(b))


# --- serialization ---------------------------------------------------------------


def test_choices_serialization_roundtrip() raises:
    def prop(n: Int, f: Float64, b: Bool, s: String) raises:
        var choices = List[ChoiceValue]()
        choices.append(ChoiceValue(integer=Int128(n) * 1000))
        choices.append(ChoiceValue(float=f))
        choices.append(ChoiceValue(boolean=b))
        var cps = List[UInt32]()
        for c in s.codepoints():
            cps.append(c.to_u32())
        choices.append(ChoiceValue(string=cps^))
        var back = choices_from_string(choices_to_string(choices))
        assert_true(back == choices)

    given(integers(), floats(), booleans(), text(), prop, settings())


def test_blob_roundtrip() raises:
    var choices = List[ChoiceValue]()
    choices.append(ChoiceValue(integer=-12345))
    choices.append(ChoiceValue(float=2.5))
    choices.append(ChoiceValue(boolean=True))
    var back = decode_blob(encode_blob(choices))
    assert_true(back == choices)
    var raised = False
    try:
        _ = decode_blob("not a blob")
    except:
        raised = True
    assert_true(raised)


def test_simpler_case_chars() raises:
    var s = IntervalSet.default_text()
    assert_equal(_simpler_case_chars(UInt32(ord("a")), s), [UInt32(ord("A"))])
    # uppercase is already simpler than lowercase
    assert_equal(len(_simpler_case_chars(UInt32(ord("A")), s)), 0)
    # a-grave -> A-grave
    assert_equal(_simpler_case_chars(0xE0, s), [UInt32(0xC0)])
    # only characters in the alphabet are offered
    assert_equal(
        len(
            _simpler_case_chars(UInt32(ord("a")), IntervalSet.from_string("ab"))
        ),
        0,
    )


def test_unicode_category_sizes() raises:
    # Unicode 17.0 counts
    assert_equal(len(category_intervals(["Nd"])), 770)
    assert_equal(len(category_intervals(["Lu"])), 1886)
    assert_equal(len(as_general_categories(["L"])), 5)
    assert_equal(len(all_categories()), 30)


def _result(
    n: Int, score: Float64, status: Status = Status.VALID
) -> ConjectureResult:
    var r = ConjectureResult(id=n + 1, status=status)
    for _ in range(n):
        r.nodes.append(
            ChoiceNode(ChoiceValue(integer=1), Constraints.integer(), False)
        )
    r.target_observations["s"] = score
    return r^


def test_pareto_dominance() raises:
    # simpler and at least as good dominates
    assert_equal(dominance(_result(1, 5.0), _result(2, 5.0)), LEFT_DOMINATES)
    assert_equal(dominance(_result(2, 5.0), _result(1, 5.0)), RIGHT_DOMINATES)
    # simpler but worse: a trade-off
    assert_equal(dominance(_result(1, 4.0), _result(2, 5.0)), NO_DOMINANCE)
    assert_equal(dominance(_result(2, 5.0), _result(2, 5.0)), EQUAL)


def test_pareto_front_keeps_tradeoffs() raises:
    var front = ParetoFront(Random(1))
    assert_true(front.add(Result(_result(3, 3.0))))
    assert_true(front.add(Result(_result(1, 1.0))))  # simpler, lower score
    assert_equal(len(front), 2)
    # dominates the 3-choice member: simpler and better
    assert_true(front.add(Result(_result(2, 4.0))))
    assert_equal(len(front), 2)
    assert_equal(len(front.evicted), 1)
    # dominated by the 2-choice member
    assert_false(front.add(Result(_result(4, 2.0))))


def test_decompositions() raises:
    var d = Decompositions()
    # é = e + combining acute
    assert_equal(d.components(0xE9), [UInt32(0x65), UInt32(0x301)])
    # ﬁ -> f, i (NFKD)
    assert_equal(d.components(0xFB01), [UInt32(ord("f")), UInt32(ord("i"))])
    # Hangul syllables are decomposed algorithmically
    assert_equal(
        d.components(0xAC01), [UInt32(0x1100), UInt32(0x1161), UInt32(0x11A8)]
    )
    assert_equal(len(d.components(UInt32(ord("a")))), 0)
    var s = IntervalSet.default_text()
    # À -> A via decomposition (its lowercase à is not simpler)
    var cands = _simpler_case_chars(0xC0, s, d^)
    assert_equal(cands[0], UInt32(ord("A")))


def test_in_memory_database() raises:
    var db = ExampleDatabase.in_memory()
    var a = List[ChoiceValue]()
    a.append(ChoiceValue(integer=5))
    db.save("k", a)
    db.save("k", a)
    assert_equal(len(db.fetch("k")), 1)
    db.delete("k", a)
    assert_equal(len(db.fetch("k")), 0)


# --- value shrinkers ---------------------------------------------------------------


def test_find_integer() raises:
    def prop(n: Int) raises:
        def below(k: Int) raises {var n} -> Bool:
            return k <= n

        assert_equal(find_integer(below), n)

    given(integers(0, 100000), prop, settings())


def test_integer_shrinker_finds_threshold() raises:
    def prop(start: Int, threshold: Int) raises:
        var t = min(threshold, start)

        def ok(v: UInt128) raises {var t} -> Bool:
            return v >= UInt128(t)

        assert_equal(Int(shrink_integer(UInt128(start), ok)), t)

    given(integers(0, 1 << 40), integers(0, 1 << 40), prop, settings())


def test_integer_shrinker_leaves_sparse_multiples() raises:
    # libhegel's examples (upstream S3): Hypothesis's moves stop at each
    # start, since none of them lands on another multiple
    def mult6(v: UInt128) raises -> Bool:
        return v > 0 and v % 6 == 0

    def mult1000(v: UInt128) raises -> Bool:
        return v > 0 and v % 1000 == 0

    assert_equal(Int(shrink_integer(UInt128(78), mult6)), 6)
    assert_equal(Int(shrink_integer(UInt128(18), mult6)), 6)
    assert_equal(Int(shrink_integer(UInt128(61_000), mult1000)), 1000)
    assert_equal(Int(shrink_integer(UInt128(976_000_000), mult1000)), 1000)


def test_float_shrinker_prefers_integers() raises:
    def gt(x: Float64) raises -> Bool:
        return x > 10.3

    assert_equal(shrink_float(1234.5678, gt), 11.0)


def test_collection_shrinker_deletes_and_sorts() raises:
    def has_three_big(xs: List[Int]) raises -> Bool:
        var n = 0
        for x in xs:
            if x >= 5:
                n += 1
        return n >= 3

    assert_equal(
        shrink_collection([9, 1, 7, 2, 8, 6], 0, has_three_big), [5, 5, 5]
    )


def test_ordering_shrinker_sorts() raises:
    def anything(xs: List[Int]) raises -> Bool:
        return True

    # items sorted by keys[item]: keys[1]=10 < keys[2]=20 < keys[0]=30
    assert_equal(shrink_ordering([2, 0, 1], [30, 10, 20], anything), [1, 2, 0])


# --- the data tree and the result cache ----------------------------------------


def _nodes(values: List[Int], hi: Int = 9) -> List[ChoiceNode]:
    var out = List[ChoiceNode]()
    for v in values:
        out.append(
            ChoiceNode(
                ChoiceValue(integer=Int128(v)),
                Constraints.integer(Int128(0), Int128(hi)),
                False,
            )
        )
    return out^


def _ints(values: List[Int]) -> List[ChoiceValue]:
    var out = List[ChoiceValue]()
    for v in values:
        out.append(ChoiceValue(integer=Int128(v)))
    return out^


def test_data_tree_records_branches() raises:
    var tree = DataTree()
    var seqs: List[List[Int]] = [[1, 1], [1, 2], [2, 5]]
    for seq in seqs:
        assert_equal(tree.record(_nodes(seq), Status.VALID), "")
    assert_equal(len(tree.nodes), 6)
    assert_equal(tree.nodes[0].n_children(), 2)
    assert_equal(
        tree.nodes[tree.nodes[0].child(ChoiceValue(integer=1))].n_children(), 2
    )
    for seq in seqs:
        var used = tree.simulate(_ints(seq))
        assert_true(Bool(used))
        assert_true(used.value() == _ints(seq))
    assert_false(Bool(tree.simulate(_ints([1, 3]))))
    assert_false(Bool(tree.simulate(_ints([3, 1]))))
    # a choice drawn past a recorded end is flaky
    assert_true(tree.record(_nodes([1, 1, 0]), Status.VALID).byte_length() > 0)


def test_data_tree_exhausts_once_every_child_is_seen() raises:
    var tree = DataTree()
    _ = tree.record(_nodes([0], hi=2), Status.VALID)
    _ = tree.record(_nodes([2], hi=2), Status.VALID)
    assert_false(tree.is_exhausted())
    var random = Random(1)
    var provider = Provider(random^, ArcPointer(Constants()))
    var prefix = tree.generate_novel_prefix(provider)
    assert_true(prefix == _ints([1]), String(prefix[0]))
    _ = tree.record(_nodes([1], hi=2), Status.VALID)
    assert_true(tree.is_exhausted())


def test_data_tree_stops_growing_at_max_nodes() raises:
    var tree = DataTree(max_nodes=3)
    assert_equal(tree.record(_nodes([1, 2, 3, 4]), Status.VALID), "")
    assert_equal(len(tree.nodes), 3)
    # cut short: not a recorded test case, nor an exhausted path
    assert_false(Bool(tree.simulate(_ints([1, 2, 3, 4]))))
    assert_false(tree.nodes[2].conclusion)
    assert_equal(tree.record(_nodes([5]), Status.VALID), "")
    assert_equal(len(tree.nodes), 3)
    assert_false(tree.is_exhausted())


def test_data_tree_notices_a_test_case_ending_differently() raises:
    var tree = DataTree()
    _ = tree.record(_nodes([1, 2]), Status.VALID)
    _ = tree.record(_nodes([1, 2]), Status.VALID)
    assert_false(Bool(tree.conflict))
    _ = tree.record(_nodes([1, 2]), Status.INVALID)
    assert_true(Bool(tree.conflict))
    var c = tree.conflict.value().copy()
    assert_true(c.last == Status.VALID and c.this == Status.INVALID)
    # failing in another place is a different ending too
    var other = DataTree()
    _ = other.record(_nodes([3]), Status.INTERESTING, "At a.mojo:1:1: Error")
    _ = other.record(_nodes([3]), Status.INTERESTING, "At a.mojo:2:1: Error")
    assert_true(Bool(other.conflict))
    assert_true("from At a.mojo:2:1" in String(other.conflict.value()))


def test_data_tree_allows_some_endings_to_vary() raises:
    var tree = DataTree()
    # failing, then passing, is left to the final replay (as in Hypothesis)
    _ = tree.record(_nodes([1]), Status.INTERESTING, "At a.mojo:1:1: Error")
    _ = tree.record(_nodes([1]), Status.VALID)
    # timings and crashes in a child process vary from run to run
    _ = tree.record(_nodes([2]), Status.VALID)
    _ = tree.record(_nodes([2]), Status.INTERESTING, "Timeout")
    _ = tree.record(_nodes([3]), Status.INTERESTING, "Crash: SIGSEGV")
    _ = tree.record(_nodes([3]), Status.INTERESTING, "Crash: SIGABRT")
    _ = tree.record(_nodes([4]), Status.VALID)
    _ = tree.record(_nodes([4]), Status.INTERESTING, "DeadlineExceeded")
    # an overrun is cut short, not an ending
    _ = tree.record(_nodes([5]), Status.VALID)
    _ = tree.record(_nodes([5]), Status.OVERRUN)
    assert_false(Bool(tree.conflict))


def test_runner_reports_a_test_case_ending_differently() raises:
    var calls = 0

    def passes_once(mut data: ConjectureData) raises {mut calls}:
        _ = data.draw_integer(Int128(0), Int128(10))
        calls += 1
        if calls > 1:
            fail("only fails when run again")

    var runner = ConjectureRunner(passes_once, Settings(database=None))
    var choices = _ints([3])
    # extend=1 skips the cache, so the test runs again
    _ = runner.cached_test_function(choices, extend=1)
    runner.check_flaky()
    _ = runner.cached_test_function(choices, extend=1)
    var msg = String()
    try:
        runner.check_flaky()
    except e:
        msg = String(e)
    assert_true("Inconsistent results from replaying" in msg, msg)
    assert_true("last: VALID" in msg, msg)
    assert_true("this: INTERESTING" in msg, msg)
    assert_true("only fails when run again" in msg, msg)


def _total(xs: List[Int]) -> Int:
    var t = 0
    for x in xs:
        t += x
    return t


def _sums(s: BoxedStrategy[Int]) raises -> BoxedStrategy[Int]:
    return boxed(map(lists(s.copy(), max_size=3), _total))


def test_recursive_retries_rather_than_rejecting() raises:
    # with max_leaves=1, most lists of two or more leaves run out; each such
    # attempt is retried, so no test case is invalid
    def prop(mut data: ConjectureData) raises:
        _ = data.draw(recursive(integers(0, 9), _sums, max_leaves=1))

    var runner = ConjectureRunner(
        prop, Settings(database=None, max_examples=100)
    )
    runner.run()
    assert_equal(runner.invalid_count, 0)
    assert_true(runner.valid_count >= 100, String(runner.valid_count))


def test_runner_gives_up_when_under_one_percent_are_valid() raises:
    # Hypothesis's rule: stop once invalid test cases outnumber
    # 458 + 100 * valid, 99% certain that under 1% are valid
    def rare(mut data: ConjectureData) raises:
        if data.draw_integer(Int128(0), Int128(1_000_000)) != 123_457:
            data.mark_invalid()

    var settings = Settings(database=None, max_examples=100)
    settings.suppress_health_check.append(HealthCheck.filter_too_much)
    var runner = ConjectureRunner(rare, settings)
    var msg = String()
    try:
        runner.run()
    except e:
        msg = String(e)
    assert_true("Unsatisfiable" in msg, msg)
    assert_equal(runner.valid_count, 0)
    var rejected = runner.invalid_count + runner.overrun_count
    assert_true(rejected >= 459 and rejected <= 461, String(rejected))
    assert_true("< 1% of test cases" in runner.exit_reason, runner.exit_reason)


def test_runner_stops_looking_for_bugs_after_ten_seconds() raises:
    def fails(mut data: ConjectureData) raises:
        _ = data.draw_integer(Int128(0), Int128(10))
        fail("always")

    var runner = ConjectureRunner(fails, Settings(database=None))
    _ = runner.cached_test_function(_ints([3]))
    assert_true(runner.should_generate_more())
    runner.first_bug_found_ns -= 11 * 1_000_000_000
    assert_false(runner.should_generate_more())


def _shrink_pinned(tag_hi: Int, start: List[Int]) raises -> List[Int]:
    """Shrink x, tag, y, z from `start`, where x, y and z must stay equal
    and at least 5, and the tag at least 7."""

    def pinned(mut data: ConjectureData) raises {tag_hi}:
        var x = data.draw_integer(Int128(0), Int128(100))
        var tag = data.draw_integer(Int128(0), Int128(tag_hi))
        var y = data.draw_integer(Int128(0), Int128(100))
        var z = data.draw_integer(Int128(0), Int128(100))
        if x == y and y == z and x >= 5 and tag >= 7:
            fail("pinned")

    var runner = ConjectureRunner(pinned, Settings(database=None))
    var target = runner.cached_test_function(_ints(start))
    var sh = Shrinker(runner^, target)
    sh.shrink()
    var out = List[Int]()
    for n in sh.target[].nodes:
        out.append(Int(n.value.i))
    return out^


def test_stalled_duplicates_shrink_in_subgroups() raises:
    # Once the tag coincides with the others, the group of four can't go
    # below 7 and no pair can move alone (upstream S4). The subgroup of the
    # same constraints moves, or with them all alike, the group with the
    # tag left out.
    assert_equal(_shrink_pinned(1000, [7, 7, 7, 7]), [5, 7, 5, 5])
    assert_equal(_shrink_pinned(100, [7, 7, 7, 7]), [5, 7, 5, 5])
    assert_equal(_shrink_pinned(100, [60, 60, 60, 60]), [5, 7, 5, 5])


def test_shrinking_stops_at_the_runs_time_limit() raises:
    def big(mut data: ConjectureData) raises:
        if data.draw_integer(Int128(0), Int128(1000)) > 10:
            fail("big")

    var runner = ConjectureRunner(big, Settings(database=None))
    var target = runner.cached_test_function(_ints([500]))
    # the limit is for the whole shrink phase, so it may have passed already
    runner.finish_shrinking_ns = perf_counter_ns() - 1
    var sh = Shrinker(runner^, target)
    sh.shrink()
    assert_equal(sh.shrinks, 0)
    assert_true(sh.runner.shrink_time_exceeded)


def test_targeting_stays_within_the_budget() raises:
    # as in Hypothesis, with fewer than 1000 examples one targeting pass
    # runs halfway through and ends with the run: an unbounded score
    # doesn't buy extra test cases
    def climb(mut data: ConjectureData) raises:
        var x = data.draw(integers())
        data.target(Float64(x))

    var runner = ConjectureRunner(
        climb, Settings(database=None, max_examples=100)
    )
    runner.run()
    assert_true(runner.valid_count <= 102, String(runner.valid_count))
    assert_true(runner.scores_at_last_pass, "no targeting pass ran")


def test_provider_favors_bounds_when_asked() raises:
    var provider = Provider(Random(7), ArcPointer(Constants()))
    var biased = Constraints.integer(
        Int128(-500), Int128(500), bias_bounds=True
    )
    var plain = Constraints.integer(Int128(-500), Int128(500))
    var near = 0  # draws within one of a bound
    var near_plain = 0
    for _ in range(12_800):
        var x = provider.draw_integer(biased)
        assert_true(-500 <= x and x <= 500)
        if x <= -499 or x >= 499:
            near += 1
        var y = provider.draw_integer(plain)
        if y <= -499 or y >= 499:
            near_plain += 1
    # 6 in 128 expected: about 600
    assert_true(near > 450 and near < 750, String(near))
    assert_true(near_plain < 100, String(near_plain))
    assert_false(biased == plain)
    # a range too small to need it, or without bounds, is left alone
    var small = Constraints.integer(Int128(0), Int128(1), bias_bounds=True)
    for _ in range(100):
        var z = provider.draw_integer(small)
        assert_true(z == 0 or z == 1)


def _many_draws(mut data: ConjectureData) raises:
    # overruns after about 2950 choices
    for _ in range(5000):
        _ = data.draw_integer(Int128(0), Int128(1000))


def test_result_cache_holds_a_bounded_number_of_choices() raises:
    var runner = ConjectureRunner(
        _many_draws, Settings(database=None, seed=UInt64(3))
    )
    for _ in range(200):
        var data = runner.new_data(List[ChoiceValue]())
        _ = runner.test_function(data)
        assert_true(runner.cache_choices <= CACHE_CHOICES)
    assert_true(len(runner.cache) < 200, String(len(runner.cache)))


# --- the CI profile and PROPTEST_* values ----------------------------------


def _set_env(name: String, value: Optional[String]):
    """Set `name` to `value`, or unset it if `value` is None."""
    if value:
        _ = setenv(name, value.value())
    else:
        _ = unsetenv(name)


def _saved_env(name: String) -> Optional[String]:
    var v = getenv(name, "\x00unset")
    if v == "\x00unset":
        return None
    return v^


def test_ci_profile_changes_only_defaults() raises:
    var saved_profile = _saved_env("PROPTEST_PROFILE")
    var saved_db = _saved_env("PROPTEST_DATABASE")
    var saved_ci = _saved_env("CI")
    try:
        _ = unsetenv("PROPTEST_DATABASE")
        _ = setenv("PROPTEST_PROFILE", "ci")
        var s = Settings().with_env_overrides()
        assert_false(Bool(s.database))
        assert_false(Bool(s.deadline))
        assert_true(s.print_blob)
        assert_true(s.suppressed(HealthCheck.too_slow))
        assert_equal(s.seed, None)
        assert_false(s.derandomize)
        # Settings made in the code win ...
        var own = Settings(database=String("db"), deadline=50.0)
        var t = own.with_env_overrides()
        assert_equal(t.database.value(), "db")
        assert_equal(t.deadline.value(), 50.0)
        # ... and so does a PROPTEST_* variable
        _ = setenv("PROPTEST_DATABASE", "/tmp/somewhere")
        assert_equal(
            Settings().with_env_overrides().database.value(), "/tmp/somewhere"
        )
        _ = setenv("PROPTEST_DATABASE", ".proptest/examples")
        assert_equal(
            Settings().with_env_overrides().database.value(),
            ".proptest/examples",
        )
        _ = unsetenv("PROPTEST_DATABASE")
        # Detected from CI, unless the default profile is asked for
        _ = setenv("CI", "true")
        assert_true(is_in_ci())
        _ = unsetenv("PROPTEST_PROFILE")
        assert_true(Settings().with_env_overrides().print_blob)
        _ = setenv("PROPTEST_PROFILE", "default")
        var d = Settings().with_env_overrides()
        assert_false(d.print_blob)
        assert_true(Bool(d.deadline))
    finally:
        _set_env("PROPTEST_PROFILE", saved_profile)
        _set_env("PROPTEST_DATABASE", saved_db)
        _set_env("CI", saved_ci)


def test_malformed_env_values_are_reported() raises:
    var cases: List[Tuple[String, String]] = [
        ("PROPTEST_MAX_EXAMPLES", "lots"),
        ("PROPTEST_MAX_EXAMPLES", "0"),
        ("PROPTEST_SEED", "-3"),
        ("PROPTEST_VERBOSITY", "loud"),
        ("PROPTEST_FORK", "yes"),
        ("PROPTEST_TIMEOUT", "-5"),
        ("PROPTEST_TIMEOUT", "soon"),
        ("PROPTEST_WORKERS", "many"),
        ("PROPTEST_PROFILE", "fast"),
    ]
    for c in cases:
        var saved = _saved_env(c[0])
        var msg = String()
        _ = setenv(c[0], c[1])
        try:
            # malformed even though the code's own setting means it's unused
            _ = Settings(max_examples=7).with_env_overrides()
        except e:
            msg = String(e)
        _set_env(c[0], saved)
        assert_true("InvalidArgument" in msg, c[0] + "=" + c[1])
        assert_true(c[0] in msg, msg)
    # Well-formed values are taken
    var saved = _saved_env("PROPTEST_FORK")
    _ = setenv("PROPTEST_FORK", "0")
    var s = Settings().with_env_overrides()
    _set_env("PROPTEST_FORK", saved)
    assert_false(s.fork)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
