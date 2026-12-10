# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Mutating test cases: the fuzz loop's mutator and the features its
corpus keys on, shared by the fuzz loop (`proptest/fuzz.mojo`) and by
`Session` (`proptest/runners.mojo`)."""

from std.hash import hash
from std.math import ceil, log

from proptest.internal.choice import (
    ChoiceValue,
    Constraints,
    INTEGER,
    FLOAT,
    BOOLEAN,
    BYTES,
    STRING,
    choice_permitted,
    choice_simplest,
)
from proptest.internal.data import ConjectureResult, Result
from proptest.internal.exec_index import KeyTracker
from proptest.internal.provider import Constants, _boundary_byte
from proptest.internal.engine import ConjectureRunner
from proptest.internal.floats import (
    float_nan,
    neg_inf,
    next_up,
    pos_inf,
    smallest_subnormal,
)
from proptest.internal.random import Random


def _mix(a: UInt64, b: UInt64) -> UInt64:
    var z = (a ^ (b + 0x9E3779B97F4A7C15 + (a << 6) + (a >> 2))) * (
        0xBF58476D1CE4E5B9
    )
    return z ^ (z >> 31)


def _bucket(n: Int) -> UInt64:
    """AFL's hit-count buckets: 1, 2, 3, 4-7, 8-15, 16-31, 32-127, 128+."""
    if n <= 3:
        return UInt64(n)
    if n < 8:
        return 4
    if n < 16:
        return 5
    if n < 32:
        return 6
    if n < 128:
        return 7
    return 8


def test_case_features(r: ConjectureResult) -> List[UInt64]:
    """What a test case covers, in place of code coverage: each pair of a
    strategy and the strategy that drew it (by span label), with how often
    it occurred (bucketed), each event and `feature`, and how close each
    comparison made with a `Traced` value came to equality."""
    var counts = Dict[UInt64, Int]()
    for s in r.spans:
        var parent = r.spans[s.parent].label if s.parent >= 0 else UInt64(0)
        var edge = _mix(parent, s.label)
        counts[edge] = counts.get(edge, 0) + 1
    var out = List[UInt64]()
    for item in counts.items():
        out.append(_mix(item.key, _bucket(item.value)))
    for e in r.events:
        out.append(_mix(0x6576656E74, UInt64(hash(e))))
    for f in r.features:
        out.append(_mix(0x66656174, f))
    # the closest each comparison site came to equality (libFuzzer's value
    # profile), so the corpus keeps each step toward a match
    var closest = Dict[UInt64, Int]()
    for c in r.comparisons:
        if c.closeness > closest.get(c.site, -1):
            closest[c.site] = c.closeness
    for item in closest.items():
        out.append(_mix(_mix(0x636D70, item.key), UInt64(item.value)))
    return out^


def choice_keys(r: ConjectureResult) -> List[UInt64]:
    """The key of each of `r`'s choices, as `ExecIndex` computes them while
    the test runs (`internal/exec_index.mojo`)."""
    var t = KeyTracker()
    for s in range(1, len(r.spans)):
        t.start_span(max(r.spans[s].parent, 0), r.spans[s].label)
    # the innermost span open at each choice: spans start in index order,
    # each before any choice it holds, so keep a stack of open spans
    var out = List[UInt64](capacity=len(r.nodes))
    var stack: List[Int] = [0]
    var next = 1
    for k in range(len(r.nodes)):
        while next < len(r.spans) and r.spans[next].start <= k:
            var p = r.spans[next].parent
            while len(stack) > 1 and stack[len(stack) - 1] != p:
                _ = stack.pop()
            stack.append(next)
            next += 1
        while len(stack) > 1 and r.spans[stack[len(stack) - 1]].end <= k:
            _ = stack.pop()
        out.append(t.choice(stack[len(stack) - 1]))
    return out^


def _boundary(mut rnd: Random, c: Constraints, v: ChoiceValue) -> ChoiceValue:
    """A value at an edge of `c`, or near `v`: the values bugs hide at."""
    var out: ChoiceValue
    if c.kind == INTEGER:
        var x = v.i
        var k = rnd.below(8)
        var y: Int128
        if k == 0:
            y = c.min_value if c.has_min else Int128(Int64.min)
        elif k == 1:
            y = c.max_value if c.has_max else Int128(Int64.max)
        elif k == 2:
            y = x + 1
        elif k == 3:
            y = x - 1
        elif k == 4:
            y = -x
        elif k == 5:
            y = c.shrink_towards
        else:
            # just below or at a power of two that bounds a machine type
            var bits: List[Int] = [7, 8, 15, 16, 31, 32, 63, 64]
            var b = bits[Int(rnd.below(8))]
            y = (Int128(1) << Int128(b)) - Int128(rnd.below(2))
            if rnd.below(2) == 0:
                y = -y
        if c.has_min and y < c.min_value:
            y = c.min_value
        if c.has_max and y > c.max_value:
            y = c.max_value
        out = ChoiceValue(integer=y)
    elif c.kind == FLOAT:
        var k = rnd.below(13)
        var f: Float64
        if k == 0:
            f = 0.0
        elif k == 1:
            f = -0.0
        elif k == 2:
            f = 1.0
        elif k == 3:
            f = -1.0
        elif k == 4:
            f = pos_inf()
        elif k == 5:
            f = neg_inf()
        elif k == 6:
            f = float_nan()
        elif k == 7:
            f = Float64.max_finite
        elif k == 8:
            f = smallest_subnormal()
        elif k == 9:
            f = 2.2250738585072014e-308
        elif k == 10:
            f = c.fmin
        elif k == 11:
            f = c.fmax
        else:
            f = next_up(v.f)
        out = ChoiceValue(float=f)
    elif c.kind == BOOLEAN:
        out = ChoiceValue(boolean=v.i == 0)
    else:
        var seq = List[UInt32]()
        var k = rnd.below(4) if c.kind == BYTES else rnd.below(3)
        if k == 3 and len(v.seq) > 0:
            # one byte set to a boundary byte
            seq = v.seq.copy()
            seq[Int(rnd.below(UInt64(len(seq))))] = _boundary_byte(rnd.below(6))
        elif k == 1:
            # repeat it
            for _ in range(2):
                for x in v.seq:
                    if len(seq) < c.max_size:
                        seq.append(x)
        elif k == 2 and len(v.seq) > 0:
            for i in range(len(v.seq) - 1):
                seq.append(v.seq[i])
        out = ChoiceValue(bytes=seq^) if c.kind == BYTES else ChoiceValue(
            string=seq^
        )
    if not choice_permitted(out, c):
        return choice_simplest(c)
    return out^


def _input_to_state(
    mut rnd: Random, p: ConjectureResult
) -> Optional[List[ChoiceValue]]:
    """Redqueen's input-to-state replacement: pick a comparison the test
    made with a `Traced` value, and set a choice equal to that value to
    what it was compared with (one either side of it, for integers, to
    get past `<` and `>`; for strings, maybe prefixed or suffixed to the
    current value instead, for `startswith`, `endswith` and `in`). None if
    no choice holds the value (it was computed from the choices, not drawn
    as is)."""
    ref c = p.comparisons[Int(rnd.below(UInt64(len(p.comparisons))))]
    var matches = List[Int]()
    for k in range(len(p.nodes)):
        ref n = p.nodes[k]
        if not n.was_forced and n.value == c.lhs:
            matches.append(k)
    if len(matches) == 0:
        return None
    var k = matches[Int(rnd.below(UInt64(len(matches))))]
    ref node = p.nodes[k]
    var v: ChoiceValue
    if c.rhs.kind == INTEGER:
        var d = Int128(Int(rnd.below(3))) - 1 if rnd.below(2) == 0 else Int128(
            0
        )
        v = ChoiceValue(integer=c.rhs.i + d)
    else:
        var seq = List[UInt32]()
        var how = rnd.below(4)
        if how == 2:
            seq = c.rhs.seq.copy()
            seq.extend(node.value.seq.copy())
        else:
            if how == 3:
                seq = node.value.seq.copy()
            seq.extend(c.rhs.seq.copy())
        v = ChoiceValue(string=seq^)
    if not choice_permitted(v, node.constraints):
        return None
    var choices = p.choices()
    choices[k] = v^
    return choices^


def _dictionary_mutation(
    mut rnd: Random, p: ConjectureResult, k: Constants
) -> Optional[List[ChoiceValue]]:
    """Use tokens from the user's dictionary (`Settings.dictionary`), one
    to three times (stacked, as AFL's havoc stage does, so a few tokens can
    appear together): a string or byte string gets a token inserted,
    written over part of it, or in place of it; an integer is set to a
    token that is a number. None if no choice can take one."""
    var free = List[Int]()
    for i in range(len(p.nodes)):
        ref n = p.nodes[i]
        if n.was_forced:
            continue
        var kind = n.constraints.kind
        if (
            kind == INTEGER
            and len(k.dict_ints) > 0
            or kind == STRING
            and len(k.dict_texts) > 0
            or kind == BYTES
        ):
            free.append(i)
    if len(free) == 0:
        return None
    var choices = p.choices()
    var changed = False
    for _ in range(1 + Int(rnd.below(3))):
        var i = free[Int(rnd.below(UInt64(len(free))))]
        ref c = p.nodes[i].constraints
        var v: ChoiceValue
        if c.kind == INTEGER:
            var d = k.dictionary_value(rnd, c)
            if not d:
                continue
            v = d.take()
        else:
            ref pool = k.dict_texts if c.kind == STRING else k.dict_bytes
            ref tok = pool[Int(rnd.below(UInt64(len(pool))))]
            ref cur = choices[i].seq
            var seq = List[UInt32]()
            var how = rnd.below(3)
            if how == 0:
                seq = tok.copy()
            else:
                # half the time at the end, which builds token sequences
                var at = len(cur) if rnd.below(2) == 0 else Int(
                    rnd.below(UInt64(len(cur) + 1))
                )
                for j in range(at):
                    seq.append(cur[j])
                seq.extend(tok.copy())
                var rest = at if how == 1 else at + len(tok)
                for j in range(rest, len(cur)):
                    seq.append(cur[j])
            v = ChoiceValue(bytes=seq^) if c.kind == BYTES else ChoiceValue(
                string=seq^
            )
        if choice_permitted(v, c):
            choices[i] = v^
            changed = True
    if not changed:
        return None
    return choices^


comptime _MEAN_MUTATIONS = 2.0
"""How many runs of choices a mutation changes, on average (geometric)."""
comptime _MEAN_RUN = 1.5
"""How many consecutive choices a run changes, on average (geometric)."""
comptime _MEAN_SEQ_RUN = 4.0
"""How many consecutive elements of a string or byte string a change
within it overwrites, on average (geometric)."""


def _geometric(mut rnd: Random, mean: Float64) -> Int:
    """A geometrically distributed count, at least 1, with mean `mean`
    (> 1), as Zest samples its mutation counts and sizes."""
    var u = rnd.random()
    return max(1, Int(ceil(log(1.0 - u) / log(1.0 - 1.0 / mean))))


def _seq_run(
    mut runner: ConjectureRunner, c: Constraints, v: ChoiceValue, zero: Bool
) -> ChoiceValue:
    """`v`, a string or byte string, with a run of its elements overwritten:
    with zeros (byte strings, when `zero`) or with elements of a fresh
    draw, so that a string keeps to its alphabet."""
    if len(v.seq) == 0:
        return runner.tree_provider.draw(c)
    var seq = v.seq.copy()
    var fresh = runner.tree_provider.draw(c)
    var start = Int(runner.random.below(UInt64(len(seq))))
    var end = min(start + _geometric(runner.random, _MEAN_SEQ_RUN), len(seq))
    for i in range(start, end):
        if zero and c.kind == BYTES:
            seq[i] = 0
        elif len(fresh.seq) > 0:
            seq[i] = fresh.seq[Int(runner.random.below(UInt64(len(fresh.seq))))]
        elif c.kind == BYTES:
            seq[i] = UInt32(runner.random.below(256))
    var out = ChoiceValue(bytes=seq^) if c.kind == BYTES else ChoiceValue(
        string=seq^
    )
    if not choice_permitted(out, c):
        return v.copy()
    return out^


def _havoc(
    mut runner: ConjectureRunner,
    p: ConjectureResult,
    free: List[Int],
    mut choices: List[ChoiceValue],
    runs: Int,
):
    """Zest's havoc: change `runs` runs of consecutive free choices, each
    of geometric length. Each choice is redrawn, set to a boundary value,
    or (strings and byte strings) has a run of its elements overwritten.
    One time in ten, every run is set to its simplest choices instead
    (Zest sets its bytes to zero)."""
    if len(free) == 0:
        return
    var zero = runner.random.below(10) == 0
    for _ in range(runs):
        var start = Int(runner.random.below(UInt64(len(free))))
        var end = min(start + _geometric(runner.random, _MEAN_RUN), len(free))
        for j in range(start, end):
            var k = free[j]
            ref c = p.nodes[k].constraints
            var seq = c.kind == BYTES or c.kind == STRING
            if zero:
                choices[k] = _seq_run(
                    runner, c, choices[k], True
                ) if seq and c.kind == BYTES else choice_simplest(c)
                continue
            var op = runner.random.below(UInt64(3) if seq else UInt64(2))
            if op == 0:
                choices[k] = runner.tree_provider.draw(c)
            elif op == 1:
                choices[k] = _boundary(runner.random, c, choices[k])
            else:
                choices[k] = _seq_run(runner, c, choices[k], False)


def mutate[
    D: def(Int) -> Result
](
    mut runner: ConjectureRunner,
    parent: Result,
    mut by_key: Bool,
    donors: Int,
    donor: D,
) -> List[ChoiceValue]:
    """A variant of `parent`'s choices: runs of values replaced (Zest's
    havoc, see `_havoc`), and maybe a span spliced in from a donor (one of
    `donor(0)` to `donor(donors - 1)`, picked only when needed, as the
    fuzz loop's corpus entries are; `parent` itself if `donors` is 0),
    deleted, duplicated, or cut off (the rest is then drawn at random).

    Sets `by_key` if the variant only changes values: it is then replayed
    by execution index (`internal/exec_index.mojo`): each choice
    goes to the draw with the key its parent's choice at that position
    had, so that a changed list length or branch doesn't shift the
    choices after it onto other draws."""
    by_key = False
    ref p = parent[]
    if len(runner.constants[].dict_bytes) > 0 and runner.random.below(4) == 0:
        var used = _dictionary_mutation(runner.random, p, runner.constants[])
        if used:
            return used.take()
    if len(p.comparisons) > 0 and runner.random.below(3) == 0:
        var replaced = _input_to_state(runner.random, p)
        if replaced:
            return replaced.take()
    var choices = p.choices()
    var free = List[Int]()
    for k in range(len(p.nodes)):
        if not p.nodes[k].was_forced:
            free.append(k)
    var structural = (
        len(free) == 0 or len(p.spans) > 0 and runner.random.below(2) == 0
    )
    # value changes keep every choice in place, so `p.spans` still apply
    var runs = _geometric(runner.random, _MEAN_MUTATIONS)
    _havoc(runner, p, free, choices, runs - 1 if structural else runs)
    if not structural or len(p.spans) == 0:
        by_key = True
        return choices^
    ref s = p.spans[Int(runner.random.below(UInt64(len(p.spans))))]
    var op = runner.random.below(4)
    var out = List[ChoiceValue]()
    for k in range(s.start):
        out.append(choices[k].copy())
    if op == 0:
        # splice in a span with the same label from another entry
        var picked = parent
        if donors > 0:
            picked = donor(Int(runner.random.below(UInt64(donors))))
        ref other = picked[]
        var matches = List[Int]()
        for i in range(len(other.spans)):
            if other.spans[i].label == s.label:
                matches.append(i)
        if len(matches) == 0:
            return choices^
        ref o = other.spans[
            matches[Int(runner.random.below(UInt64(len(matches))))]
        ]
        for k in range(o.start, o.end):
            out.append(other.nodes[k].value.copy())
    elif op == 1:
        pass  # delete the span
    elif op == 2:
        # duplicate it (e.g. a list element)
        for _ in range(2):
            for k in range(s.start, s.end):
                out.append(choices[k].copy())
    else:
        # cut off here: the rest is drawn at random
        return out^
    for k in range(s.end, len(choices)):
        out.append(choices[k].copy())
    return out^
