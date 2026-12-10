# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""A trie of every choice sequence the test has been run on.

Simplified port of `hypothesis.internal.conjecture.datatree.DataTree`. The
engine records each finished test case in the tree, and asks it for a
*novel prefix* -- a sequence of choices that no previous test case started
with -- before generating a new one. That avoids running the same input
twice, and when every branch of the tree has been fully explored (the tree
is *exhausted*, which happens for small finite search spaces such as
`booleans()` or `integers(0, 9)`), generation stops early.

Unlike Hypothesis's version this does not compress linear runs of nodes.
It keeps a node's first child inline, though, and stops growing at
`MAX_TREE_NODES` nodes: a test case that makes thousands of choices adds a
node for nearly every one, so a long run would otherwise fill the memory.
"""

from std.collections import Dict
from std.math import isnan

from proptest.internal.choice import (
    ChoiceValue,
    ChoiceNode,
    Constraints,
    INTEGER,
    FLOAT,
    BOOLEAN,
    BYTES,
    STRING,
    choice_from_index,
    choice_permitted,
)
from proptest.internal.data import Status
from proptest.internal.floats import float_to_int, is_negative
from proptest.internal.provider import Provider

comptime _MANY = UInt128(1) << 120
"""Stands for "too many children to ever exhaust"."""


def _count_strings(alphabet: Int, min_size: Int, max_size: Int) -> UInt128:
    if alphabet == 0:
        return 1
    if alphabet == 1:
        return UInt128(max_size - min_size + 1)
    var total = UInt128(0)
    var power = UInt128(1)
    for _ in range(min_size):
        power *= UInt128(alphabet)
        if power > _MANY:
            return _MANY
    for _ in range(min_size, max_size + 1):
        total += power
        if total > _MANY:
            return _MANY
        power *= UInt128(alphabet)
        if power > _MANY:
            return _MANY
    return total


def _count_floats(lo: Float64, hi: Float64) -> UInt128:
    """Number of floats in [lo, hi] (plus NaN), counting -0.0 and 0.0."""
    if is_negative(lo) == is_negative(hi):
        var a = float_to_int(lo)
        var b = float_to_int(hi)
        return UInt128(b - a + 1) if b >= a else UInt128(a - b + 1)
    # spans zero: [lo, -0.0] and [0.0, hi]
    return UInt128(float_to_int(lo) - float_to_int(-0.0) + 1) + UInt128(
        float_to_int(hi) - float_to_int(0.0) + 1
    )


def compute_max_children(c: Constraints) -> UInt128:
    """How many distinct choices `c` allows (capped at a huge number)."""
    if c.kind == INTEGER:
        if c.has_min and c.has_max:
            return UInt128(c.max_value - c.min_value) + 1
        return _MANY
    if c.kind == BOOLEAN:
        if c.p <= 5.421010862427522e-20 or c.p >= 1 - 5.421010862427522e-20:
            return 1
        return 2
    if c.kind == BYTES:
        return _count_strings(256, c.min_size, c.max_size)
    if c.kind == STRING:
        return _count_strings(c.alphabet_size(), c.min_size, c.max_size)
    # floats
    if isnan(c.fmin) or isnan(c.fmax):
        return _MANY
    var n = _count_floats(c.fmin, c.fmax)
    if c.allow_nan:
        n += 1
    return n


comptime MAX_TREE_NODES = 500_000
"""The most nodes a `DataTree` records (about 300 bytes each); past them,
the rest of a test case's choices aren't recorded, as if it had been cut
short. Hypothesis's tree has no bound."""


comptime CLEAR_TREE_AT = 200_000
"""The fuzz loop and `Session.generate` clear the DataTree when it grows
past this many nodes: a long run records every test case in it."""


struct TreeNode(Copyable):
    var constraints: Optional[Constraints]
    """The constraints of the choice made at this node, once known."""
    var forced: Bool
    var first_value: ChoiceValue
    """The value leading to the first child (if `first_child >= 0`)."""
    var first_child: Int
    """The node of the first child recorded, or -1."""
    var more: Dict[ChoiceValue, Int]
    """The other children, in the order recorded. Most nodes have just one
    child, and a `Dict` holding one takes over a kilobyte."""
    var conclusion: Bool
    """A test case finished here (no further choices were made)."""
    var status: UInt8
    """How that test case ended (a `Status` value), if `conclusion`."""
    var exhausted: Bool

    def __init__(out self):
        self.constraints = None
        self.forced = False
        self.first_value = ChoiceValue(integer=0)
        self.first_child = -1
        self.more = Dict[ChoiceValue, Int]()
        self.conclusion = False
        self.status = 0
        self.exhausted = False

    def n_children(self) -> Int:
        return 0 if self.first_child < 0 else 1 + len(self.more)

    def child(self, v: ChoiceValue) -> Int:
        """The node that choosing `v` here leads to, or -1."""
        if self.first_child < 0:
            return -1
        if self.first_value == v:
            return self.first_child
        if len(self.more) == 0:
            return -1
        return self.more.get(v, -1)

    def add_child(mut self, var v: ChoiceValue, node: Int):
        """Record that choosing `v` (not yet a child) leads to `node`."""
        if self.first_child < 0:
            self.first_value = v^
            self.first_child = node
        else:
            self.more[v^] = node


struct ReplayConflict(Copyable, Writable):
    """Two test cases made the same choices but ended differently."""

    var last: Status
    var last_origin: String
    """The earlier one's interesting origin, if it failed."""
    var this: Status
    var this_origin: String

    def __init__(
        out self,
        last: Status,
        last_origin: String,
        this: Status,
        this_origin: String,
    ):
        self.last = last
        self.last_origin = last_origin
        self.this = this
        self.this_origin = this_origin

    def write_to(self, mut writer: Some[Writer]):
        writer.write("\n  last: ", self.last)
        if self.last == Status.INTERESTING:
            writer.write(" from ", self.last_origin)
        writer.write("\n  this: ", self.this)
        if self.this == Status.INTERESTING:
            writer.write(" from ", self.this_origin)


def _varies_between_runs(origin: String) -> Bool:
    """Failures whose origin can change from run to run of a deterministic
    test: timings, and crashes in a child process (`Settings(fork=True)`),
    whose effects depend on the heap."""
    return (
        origin == "DeadlineExceeded"
        or origin == "Timeout"
        or origin.startswith("Crash: ")
    )


struct DataTree(Movable):
    """The tree of choice sequences tried so far."""

    var nodes: List[TreeNode]
    var max_nodes: Int
    """The most nodes it records (`MAX_TREE_NODES`)."""
    var origins: Dict[Int, String]
    """The interesting origin of each conclusion that failed, by node."""
    var conflict: Optional[ReplayConflict]
    """Set by `record` when a test case ends differently from an earlier
    one with the same choices; the engine takes it."""

    def __init__(out self, *, max_nodes: Int = MAX_TREE_NODES):
        self.nodes = List[TreeNode]()
        self.nodes.append(TreeNode())
        self.max_nodes = max_nodes
        self.origins = Dict[Int, String]()
        self.conflict = None

    def is_exhausted(self) -> Bool:
        return self.nodes[0].exhausted

    def record(
        mut self,
        nodes: List[ChoiceNode],
        status: Status,
        origin: String = String(),
    ) -> String:
        """Add a test case's choices, how it ended, and its interesting
        origin if it failed. Overruns were cut short, so their endpoint is
        not a real conclusion.

        Returns a description of the inconsistency if the test case shows
        that data generation is not deterministic (Hypothesis's
        `FlakyStrategyDefinition`), else an empty string. A test case that
        ends differently from an earlier one with the same choices sets
        `conflict` instead (Hypothesis's `FlakyReplay`), except for one
        that failed and now passes, which the final replay reports, and
        failures whose origin varies between runs (`_varies_between_runs`).
        """
        var complete = status != Status.OVERRUN
        var path = List[Int]()
        var cur = 0
        path.append(cur)
        for k in range(len(nodes)):
            ref n = nodes[k]
            if self.nodes[cur].conclusion:
                return String(
                    "a run drew more data after choice ",
                    k,
                    (
                        " than an earlier run with the same choices, which"
                        " stopped there"
                    ),
                )
            if not self.nodes[cur].constraints:
                self.nodes[cur].constraints = n.constraints.copy()
                self.nodes[cur].forced = n.was_forced
            elif not (self.nodes[cur].constraints.value() == n.constraints):
                return String(
                    "choice ",
                    k,
                    " was drawn under ",
                    n.constraints,
                    (
                        " but an earlier run with the same preceding choices"
                        " drew it under "
                    ),
                    self.nodes[cur].constraints.value(),
                )
            elif n.was_forced and not self.nodes[cur].forced:
                return String(
                    "choice ",
                    k,
                    " was forced, but was not forced in an earlier run",
                )
            var nxt = self.nodes[cur].child(n.value)
            if nxt < 0:
                if len(self.nodes) >= self.max_nodes:
                    # full: leave the rest unrecorded, as for an overrun
                    return String()
                nxt = len(self.nodes)
                self.nodes.append(TreeNode())
                self.nodes[cur].add_child(n.value.copy(), nxt)
            cur = nxt
            path.append(cur)
        if complete:
            if self.nodes[cur].n_children() > 0:
                return String(
                    "a run stopped after ",
                    len(nodes),
                    (
                        " choices, but an earlier run with the same choices"
                        " continued to draw more"
                    ),
                )
            if self.nodes[cur].conclusion:
                var last = Status(Int(self.nodes[cur].status))
                var last_origin = self.origins.get(cur, String())
                if (
                    (last != status or last_origin != origin)
                    and not (
                        last == Status.INTERESTING and status == Status.VALID
                    )
                    and not _varies_between_runs(last_origin)
                    and not _varies_between_runs(origin)
                    and not self.conflict
                ):
                    self.conflict = ReplayConflict(
                        last, last_origin, status, origin
                    )
            else:
                self.nodes[cur].conclusion = True
                self.nodes[cur].status = UInt8(status.value)
                if status == Status.INTERESTING:
                    self.origins[cur] = origin
        # propagate exhaustion upwards
        for k in range(len(path) - 1, -1, -1):
            if not self._check_exhausted(path[k]):
                break
        return String()

    def _check_exhausted(mut self, i: Int) -> Bool:
        ref node = self.nodes[i]
        if node.exhausted:
            return True
        if node.conclusion:
            node.exhausted = True
            return True
        if not node.constraints:
            return False
        var limit = UInt128(1) if node.forced else compute_max_children(
            node.constraints.value()
        )
        if UInt128(node.n_children()) < limit:
            return False
        if node.first_child >= 0 and not self.nodes[node.first_child].exhausted:
            return False
        for child in node.more.values():
            if not self.nodes[child].exhausted:
                return False
        self.nodes[i].exhausted = True
        return True

    def simulate(
        self, choices: List[ChoiceValue]
    ) -> Optional[List[ChoiceValue]]:
        """If running the test on `choices` is known to end exactly as a
        recorded test case did, the choices that test case actually used
        (a prefix of `choices`, with forced values substituted)."""
        var used = List[ChoiceValue]()
        var cur = 0
        var k = 0
        while True:
            ref node = self.nodes[cur]
            if node.conclusion:
                return used^
            if not node.constraints or k >= len(choices):
                return None
            var nxt = -1
            if node.forced:
                if node.first_child >= 0:
                    used.append(node.first_value.copy())
                    nxt = node.first_child
            else:
                ref v = choices[k]
                if not choice_permitted(v, node.constraints.value()):
                    return None
                nxt = node.child(v)
                if nxt >= 0:
                    used.append(v.copy())
            if nxt < 0:
                return None
            cur = nxt
            k += 1

    def extend_randomly(
        self,
        prefix: List[ChoiceValue],
        mut provider: Provider,
        max_choices: Int,
    ) -> Optional[List[ChoiceValue]]:
        """Follow `prefix` through the tree, then continue with random choices
        until reaching a part of the tree not yet explored. Returns the
        choices up to and including the first new one, or None if the walk
        ends at a recorded test case (running it would repeat that case)."""
        var out = List[ChoiceValue]()
        var cur = 0
        for v in prefix:
            ref node = self.nodes[cur]
            if node.conclusion:
                return None
            if not node.constraints:
                return prefix.copy()
            var nxt = node.child(v)
            if nxt < 0:
                return prefix.copy()
            cur = nxt
            out.append(v.copy())
        while len(out) < max_choices:
            ref node = self.nodes[cur]
            if node.conclusion:
                return None
            if not node.constraints:
                return out^
            var v: ChoiceValue
            if node.forced:
                if node.first_child < 0:
                    return out^
                v = node.first_value.copy()
            else:
                v = provider.draw(node.constraints.value())
                if not choice_permitted(v, node.constraints.value()):
                    return out^
            var nxt = node.child(v)
            if nxt < 0:
                out.append(v^)
                return out^
            cur = nxt
            out.append(v^)
        return out^

    def generate_novel_prefix(
        mut self, mut provider: Provider
    ) -> List[ChoiceValue]:
        """A choice sequence that no recorded test case starts with (assuming
        the tree is not exhausted). The engine extends it randomly."""
        var prefix = List[ChoiceValue]()
        var cur = 0
        while True:
            if not self.nodes[cur].constraints or self.nodes[cur].conclusion:
                return prefix^
            var c = self.nodes[cur].constraints.value().copy()
            if self.nodes[cur].forced:
                if self.nodes[cur].first_child < 0:
                    return prefix^
                prefix.append(self.nodes[cur].first_value.copy())
                cur = self.nodes[cur].first_child
                continue
            var next_node = -1
            # random draws first: in big spaces they are almost always novel
            for _ in range(8):
                var v = provider.draw(c)
                if not choice_permitted(v, c):
                    continue
                var child = self.nodes[cur].child(v)
                if child < 0:
                    prefix.append(v^)
                    return prefix^
                if not self.nodes[child].exhausted:
                    prefix.append(v^)
                    next_node = child
                    break
            if next_node < 0:
                # enumerate small spaces for an unseen value
                var limit = compute_max_children(c)
                if (
                    UInt128(self.nodes[cur].n_children()) < limit
                    and limit <= 4096
                ):
                    for k in range(Int(limit)):
                        try:
                            var v = choice_from_index(UInt128(k), c)
                            if self.nodes[cur].child(v) < 0:
                                prefix.append(v^)
                                return prefix^
                        except:
                            break
                # otherwise any non-exhausted child
                ref node = self.nodes[cur]
                if node.first_child >= 0 and not (
                    self.nodes[node.first_child].exhausted
                ):
                    prefix.append(node.first_value.copy())
                    next_node = node.first_child
                else:
                    for item in node.more.items():
                        if not self.nodes[item.value].exhausted:
                            prefix.append(item.key.copy())
                            next_node = item.value
                            break
            if next_node < 0:
                # everything below is exhausted (stale bookkeeping)
                _ = self._check_exhausted(cur)
                return prefix^
            cur = next_node
