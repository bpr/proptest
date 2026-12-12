# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Tests for combinatorial thinning (`thinned`, `internal/thinning.mojo`)."""

from std.collections import Set
from std.memory import ArcPointer
from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from proptest import *
from proptest.internal.provider import Constants, Provider
from proptest.internal.thinning import span_combinations

comptime TREE: UInt64 = 0x7472656573


def _tree(mut data: ConjectureData, depth: Int) raises -> String:
    """A red-black-style tree, every node in a span: `E`, or `(B l k r)`
    / `(R l k r)`."""
    data.start_span(TREE)
    var out = String("E")
    if depth > 0 and data.draw_boolean():
        var color = "B" if data.draw_boolean() else "R"
        var l = _tree(data, depth - 1)
        var k = data.draw_integer(Int128(0), Int128(100))
        var r = _tree(data, depth - 1)
        out = String("(", color, " ", l, " ", k, " ", r, ")")
    data.stop_span()
    return out^


@fieldwise_init
struct Trees(Copyable, Strategy):
    comptime Value = String
    var depth: Int

    def do_draw(self, mut data: ConjectureData) raises -> String:
        return _tree(data, self.depth)


def _ints(*values: Int) -> List[ChoiceValue]:
    var out = List[ChoiceValue]()
    for v in values:
        out.append(ChoiceValue(integer=Int128(v)))
    return out^


def _data(
    var prefix: List[ChoiceValue],
    constants: ArcPointer[Constants],
    seed: UInt64 = 1,
) -> ConjectureData:
    return ConjectureData(prefix^, Provider(Random(seed), constants))


def _combos(var prefix: List[ChoiceValue], strength: Int) raises -> Set[UInt64]:
    """The combinations of the tree that `prefix` draws."""
    var data = _data(prefix^, ArcPointer(Constants()))
    _ = data.draw(Trees(3))
    return span_combinations(data.spans, data.nodes, 2, strength, 0)


def _black_over(red: Bool) -> List[ChoiceValue]:
    """`(B (C E 1 E) 2 E)`, with C red or black."""
    var out = List[ChoiceValue]()
    out.append(ChoiceValue(boolean=True))
    out.append(ChoiceValue(boolean=True))  # black
    out.append(ChoiceValue(boolean=True))
    out.append(ChoiceValue(boolean=not red))
    out.append(ChoiceValue(boolean=False))
    out.extend(_ints(1))
    out.append(ChoiceValue(boolean=False))
    out.extend(_ints(2))
    out.append(ChoiceValue(boolean=False))
    return out^


def test_combinations_are_paths_of_shapes() raises:
    var red = _combos(_black_over(True), 2)
    var black = _combos(_black_over(False), 2)
    # shapes: B, R (or B), E; paths of one: 3 (2 with two black nodes);
    # of two: B-R, B-E, R-E (with E counted under both nodes)
    assert_equal(len(_combos(_black_over(True), 1)), 3)
    assert_equal(len(_combos(_black_over(False), 1)), 2)
    assert_equal(len(red), 3 + 3)
    assert_equal(len(black), 2 + 2)  # B, E, B-B, B-E
    # "a red node below a black one" is in one only
    var only_red = 0
    for c in red:
        if c not in black:
            only_red += 1
    assert_true(only_red >= 2)  # R, B-R, R-E


def test_strength_three_counts_sparse_paths() raises:
    # (B (R (B E 1 E) 2 E) 3 E): B > R > B > E, a chain of four shapes
    # (two distinct B nodes share a shape)
    var prefix = List[ChoiceValue]()
    prefix.append(ChoiceValue(boolean=True))
    prefix.append(ChoiceValue(boolean=True))
    prefix.append(ChoiceValue(boolean=True))
    prefix.append(ChoiceValue(boolean=False))
    prefix.append(ChoiceValue(boolean=True))
    prefix.append(ChoiceValue(boolean=True))
    prefix.append(ChoiceValue(boolean=False))
    prefix.extend(_ints(1))
    prefix.append(ChoiceValue(boolean=False))
    prefix.extend(_ints(2))
    prefix.append(ChoiceValue(boolean=False))
    prefix.extend(_ints(3))
    prefix.append(ChoiceValue(boolean=False))
    var two = _combos(prefix.copy(), 2)
    var three = _combos(prefix^, 3)
    assert_true(len(three) > len(two))
    for c in two:
        assert_true(c in three)


def _boolean_tree(mut data: ConjectureData, depth: Int) raises -> Int:
    """A tree of nodes with a color, which draws its booleans in spans."""
    data.start_span(TREE)
    var n = 0
    if depth > 0 and data.draw(booleans()):
        _ = data.draw(booleans())
        n = 1 + _boolean_tree(data, depth - 1)
    data.stop_span()
    return n


def test_a_color_drawn_in_its_own_span_is_the_nodes_tag() raises:
    # the same trees, with the color drawn with `booleans()`: the node's
    # shape still tells red from black
    def combos(red: Bool) raises -> Set[UInt64]:
        var prefix = List[ChoiceValue]()
        prefix.append(ChoiceValue(boolean=True))
        prefix.append(ChoiceValue(boolean=red))
        prefix.append(ChoiceValue(boolean=False))
        var data = _data(prefix^, ArcPointer(Constants()))
        data.start_span(TREE + 1)
        _ = _boolean_tree(data, 2)
        data.stop_span()
        return span_combinations(data.spans, data.nodes, 2, 1, 0)

    var a = combos(True)
    var b = combos(False)
    assert_equal(len(a), 2)  # the node and E: the booleans add no shapes
    var same = 0
    for c in a:
        if c in b:
            same += 1
    assert_equal(same, 1)  # only E


def _variants_seen(candidates: Int) raises -> Int:
    """How many of eight variants eight draws cover, in one run."""
    var constants = ArcPointer(Constants())
    var s = thinned(
        sampled_from([0, 1, 2, 3, 4, 5, 6, 7]),
        candidates=candidates,
        strength=1,
    )
    var seen = Set[Int]()
    for seed in range(8):
        var data = _data(List[ChoiceValue](), constants, UInt64(seed + 1))
        seen.add(data.draw(s))
    return len(seen)


def test_thinning_covers_new_combinations_first() raises:
    # thinned, each draw picks a variant not yet seen; generated afresh,
    # eight draws cover all eight one time in 400
    assert_equal(_variants_seen(64), 8)
    assert_true(_variants_seen(1) < 8)


def _variants_after_a_prefix(candidates: Int) raises -> Int:
    """As `_variants_seen`, with each test case replaying its first choice
    (as after the engine's novel prefix)."""
    var constants = ArcPointer(Constants())
    var s = thinned(
        tuples(booleans(), sampled_from([0, 1, 2, 3, 4, 5, 6, 7])),
        candidates=candidates,
        strength=1,
    )
    var seen = Set[Int]()
    for seed in range(8):
        var prefix = List[ChoiceValue]()
        prefix.append(ChoiceValue(boolean=True))
        var data = _data(prefix^, constants, UInt64(seed + 1))
        var t = data.draw(s)
        assert_true(t[0])
        seen.add(t[1])
    return len(seen)


def test_thinning_follows_a_replayed_prefix() raises:
    assert_equal(_variants_after_a_prefix(64), 8)
    assert_true(_variants_after_a_prefix(1) < 8)


def test_a_thinned_draw_holds_only_the_chosen_candidate() raises:
    var s = thinned(Trees(4), candidates=8)
    var data = _data(List[ChoiceValue](), ArcPointer(Constants()))
    var v = data.draw(s)
    var choices = List[ChoiceValue]()
    for n in data.nodes:
        choices.append(n.value.copy())
    # replayed without thinning, the same choices draw the same tree, with
    # nothing left over
    var plain = _data(choices.copy(), ArcPointer(Constants()))
    assert_equal(plain.draw(Trees(4)), v)
    assert_equal(len(plain.nodes), len(choices))
    # and replaying the thinned draw doesn't thin
    var replay = _data(choices^, ArcPointer(Constants()))
    assert_equal(replay.draw(s), v)
    assert_equal(len(replay.nodes), len(plain.nodes))


def test_a_thinned_failure_shrinks_as_without_thinning() raises:
    def big(xs: List[Int]) -> Bool:
        var total = 0
        for x in xs:
            total += x
        return total > 100

    var plain = find(lists(integers(0, 100)), big)
    var thin = find(thinned(lists(integers(0, 100))), big)
    assert_equal(thin, plain)


def test_thinned_under_given_runs_every_example() raises:
    var calls = 0

    def prop(t: String) raises {mut calls}:
        calls += 1

    given(thinned(Trees(5)), prop, Settings(max_examples=50, database=None))
    assert_true(calls >= 50)


def test_thinned_rejects_bad_arguments() raises:
    with assert_raises(contains="candidates"):
        _ = thinned(booleans(), candidates=0)
    with assert_raises(contains="strength"):
        _ = thinned(booleans(), strength=0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
