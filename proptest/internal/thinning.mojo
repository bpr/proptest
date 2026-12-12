# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Combinatorial coverage of drawn values, for `thinned` (after QuickCover:
Goldstein, Hughes, Lampropoulos and Pierce, "Do Judge a Test by its
Cover", ESOP 2021).

QuickCover describes a value of an algebraic data type by its
constructors, and a *t-way description* by a sequence of up to `t`
constructors, each below the one before it, not necessarily directly
(a "sparse" path). Thinning generates several candidates and keeps the
one with the most descriptions not yet covered.

proptest sees a value through its draw: a tree of spans. A span's
*shape* stands in for its constructor: the span's label, and the values
of its *tag* choices: booleans, and integers with at most `TAG_VALUES`
possible values (a `one_of` index, a "one more element?" flag, a color).
A tag counts toward the span it was made in, or, when it is the only
choice of a child span with another label (a color drawn with
`booleans()`), toward that child's parent. A red-black tree node drawn
as `(is_node, is_black, left, key, value, right)` thus has the shapes
"empty", "black node" and "red node". Spans of one non-tag choice (a
key, say) and empty spans stand for no constructor.
"""

from std.collections import Set

from proptest.internal.choice import BOOLEAN, INTEGER, ChoiceNode
from proptest.internal.comparisons import mix
from proptest.internal.data import Span

comptime TAG_VALUES = 16
"""An integer choice with at most this many possible values is a tag."""


def _is_tag(node: ChoiceNode) -> Bool:
    ref c = node.constraints
    if c.kind == BOOLEAN:
        return True
    return (
        c.kind == INTEGER
        and c.has_min
        and c.has_max
        and c.max_value - c.min_value < Int128(TAG_VALUES)
    )


def span_combinations(
    spans: List[Span],
    nodes: List[ChoiceNode],
    root: Int,
    strength: Int,
    salt: UInt64,
) -> Set[UInt64]:
    """The sparse paths of up to `strength` shapes in the span tree below
    (and including) span `root`, as hashes salted with `salt`. `spans` and
    `nodes` are a test case's; `root` is the span of the value's draw,
    and every later span is inside it."""
    var out = Set[UInt64]()
    var n_spans = len(spans)
    if root >= n_spans:
        return out^
    ref top = spans[root]
    # the innermost span holding each node of the value
    var owner = List[Int](length=top.end - top.start, fill=root)
    var children = List[Int](length=n_spans, fill=0)
    for j in range(root + 1, n_spans):
        ref sp = spans[j]
        children[sp.parent] += 1
        for k in range(sp.start, sp.end):
            owner[k - top.start] = j
    # A span of one tag choice with another label than its parent's is a
    # field of the parent (a color drawn with `booleans()`): its tag goes
    # to the parent. With the parent's label, it is a constructor of its
    # own (an empty tree). Spans of one other choice are values, and empty
    # spans add nothing: neither stands for a constructor.
    var kept = List[Bool](length=n_spans, fill=True)
    var folded = List[Bool](length=n_spans, fill=False)
    for j in range(root + 1, n_spans):
        ref sp = spans[j]
        var size = sp.end - sp.start
        if children[j] > 0 or size > 1:
            continue
        kept[j] = False
        if size == 1 and _is_tag(nodes[sp.start]):
            if sp.label == spans[sp.parent].label:
                kept[j] = True
            else:
                folded[j] = True
    var shape = List[UInt64](length=n_spans, fill=0)
    for j in range(root, n_spans):
        shape[j] = mix(salt, spans[j].label)
    for k in range(top.start, top.end):
        ref node = nodes[k]
        if not _is_tag(node):
            continue
        var at = owner[k - top.start]
        if folded[at]:
            at = spans[at].parent
        shape[at] = mix(shape[at], UInt64(node.value.i + 1))
    # the nearest kept ancestor of each span
    var up = List[Int](length=n_spans, fill=-1)
    for j in range(root + 1, n_spans):
        var p = spans[j].parent
        up[j] = p if kept[p] else up[p]
    var chain = List[UInt64]()
    for j in range(root, n_spans):
        if not kept[j]:
            continue
        # this span's shape, after any `strength - 1` of its ancestors'
        chain.clear()
        var a = up[j]
        while a >= root:
            chain.append(shape[a])
            a = up[a]
        _paths(chain, 0, strength - 1, shape[j], out)
    return out^


def _paths(
    chain: List[UInt64],
    start: Int,
    room: Int,
    acc: UInt64,
    mut out: Set[UInt64],
):
    """Add `acc` extended by every subsequence of `chain[start:]` of at most
    `room` shapes (nearest ancestor first)."""
    out.add(acc)
    if room == 0:
        return
    for i in range(start, len(chain)):
        _paths(chain, i + 1, room - 1, mix(acc, chain[i]), out)
