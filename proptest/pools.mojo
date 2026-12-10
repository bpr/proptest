# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Seed pools for runners written with the kit (`proptest.runners`): which
test cases to mutate, and when to generate afresh instead.

A runner asks its pool for a parent (`sample`), mutates it or generates
a test case afresh if there is none, runs it, and gives it back to the
pool (`offer`):

```mojo
var pool = HeapPool(utility, energy=100)
var parent = pool.sample(session.random)
var tc = session.run(session.mutate(parent.value())) if parent else session.generate()
_ = pool.offer(tc, parent)
```

`HeapPool`, `QueuePool` and `SingletonPool` are the pools of "Programmable
Property-Based Testing" (Keles et al., ICFP 2026, after its Rocq
library). Each one takes a utility function, `def(TestCase) -> Float64`:
the higher, the more promising a test case. A valid test case is kept
if its utility beats the best in the pool (the paper's hill-climbing
`Utility`). Each kept test case has an energy: how many mutations of it
in a row may fail to be kept before the pool gives up on it.
`CoveragePool` is the fuzz loop's corpus, kept by coverage.
"""

from std.collections import Set

from proptest.internal.choice import sort_key_less
from proptest.internal.data import Result, Status
from proptest.internal.mutate import test_case_features
from proptest.internal.random import Random
from proptest.runners import TestCase


trait SeedPool(Deinitable, Movable, Sized):
    """Which test cases to mutate, and when to generate afresh instead
    (the paper's `SeedPool`)."""

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        """A parent to mutate, or None to generate a test case afresh."""
        ...

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        """Consider a test case that has run: mutated from `parent`, or
        generated afresh if `parent` is None. Returns whether the pool
        kept it. A pool that doesn't may spend the parent's energy (the
        paper's `revise`)."""
        ...

    def best(self) -> Optional[TestCase]:
        """The most promising test case in the pool."""
        ...


@fieldwise_init
struct _Seed(Copyable):
    var tc: TestCase
    var utility: Float64
    var energy: Int
    """Mutations left that may go unkept (negative: no limit)."""
    var order: Int
    """When it joined the pool (the newer wins a tie)."""


def _same(a: TestCase, b: TestCase) -> Bool:
    return a.result[].id == b.result[].id


def _check_energy(energy: Int) raises:
    if energy == 0 or energy < -1:
        raise Error(
            "InvalidArgument: energy must be positive, or -1 for no limit"
        )


# ===----------------------------------------------------------------------=== #
# The paper's pools
# ===----------------------------------------------------------------------=== #


struct HeapPool[U: def(TestCase) -> Float64](SeedPool):
    """Test cases in a max-heap by utility. The best one is mutated until
    `energy` mutations in a row go unkept; then it is dropped, and the
    next best is mutated. Generates afresh only while the pool is empty.
    The best pool in the paper's study (the paper's heap seed pool)."""

    var utility: Self.U
    var energy: Int
    var _heap: List[_Seed]
    var _added: Int

    def __init__(out self, var utility: Self.U, *, energy: Int = 100) raises:
        _check_energy(energy)
        self.utility = utility^
        self.energy = energy
        self._heap = List[_Seed]()
        self._added = 0

    def __len__(self) -> Int:
        return len(self._heap)

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        if len(self._heap) == 0:
            return None
        return self._heap[0].tc.copy()

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        if tc.status() == Status.VALID:
            var u = self.utility(tc)
            if len(self._heap) == 0 or u > self._heap[0].utility:
                self._added += 1
                self._heap.append(_Seed(tc.copy(), u, self.energy, self._added))
                self._up(len(self._heap) - 1)
                return True
        if (
            parent
            and len(self._heap) > 0
            and _same(parent.value(), self._heap[0].tc)
        ):
            self._heap[0].energy -= 1
            if self._heap[0].energy == 0:
                self._pop()
        return False

    def best(self) -> Optional[TestCase]:
        if len(self._heap) == 0:
            return None
        return self._heap[0].tc.copy()

    def _above(self, i: Int, j: Int) -> Bool:
        ref a = self._heap[i]
        ref b = self._heap[j]
        return a.utility > b.utility or (
            a.utility == b.utility and a.order > b.order
        )

    def _up(mut self, var i: Int):
        while i > 0:
            var p = (i - 1) // 2
            if not self._above(i, p):
                return
            self._heap.swap_elements(i, p)
            i = p

    def _pop(mut self):
        var last = len(self._heap) - 1
        self._heap.swap_elements(0, last)
        _ = self._heap.pop()
        var i = 0
        var n = len(self._heap)
        while True:
            var top = i
            for c in range(2 * i + 1, min(2 * i + 3, n)):
                if self._above(c, top):
                    top = c
            if top == i:
                return
            self._heap.swap_elements(i, top)
            i = top


struct QueuePool[U: def(TestCase) -> Float64](SeedPool):
    """Test cases in a queue, in the order they were kept. First in, first
    out (FuzzChick's default): the oldest is mutated, then goes to the
    back, until `energy` mutations of it went unkept. With `lifo=True`,
    the newest is mutated until its energy runs out. Generates afresh
    only while the pool is empty. The paper's FIFO and FILO queue seed
    pools."""

    var utility: Self.U
    var energy: Int
    var lifo: Bool
    var _queue: List[_Seed]
    var _best: Float64
    var _added: Int

    def __init__(
        out self, var utility: Self.U, *, energy: Int = 100, lifo: Bool = False
    ) raises:
        _check_energy(energy)
        self.utility = utility^
        self.energy = energy
        self.lifo = lifo
        self._queue = List[_Seed]()
        self._best = 0
        self._added = 0

    def __len__(self) -> Int:
        return len(self._queue)

    def _next(self) -> Int:
        return len(self._queue) - 1 if self.lifo else 0

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        if len(self._queue) == 0:
            return None
        return self._queue[self._next()].tc.copy()

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        if tc.status() == Status.VALID:
            var u = self.utility(tc)
            if len(self._queue) == 0 or u > self._best:
                self._added += 1
                self._best = u
                self._queue.append(
                    _Seed(tc.copy(), u, self.energy, self._added)
                )
                return True
        if not parent or len(self._queue) == 0:
            return False
        var k = self._next()
        if not _same(parent.value(), self._queue[k].tc):
            return False
        if self.lifo:
            self._queue[k].energy -= 1
            if self._queue[k].energy == 0:
                _ = self._queue.pop()
                self._reset_best()
        else:
            var s = self._queue.pop(0)
            s.energy -= 1
            if s.energy != 0:
                self._queue.append(s^)
            else:
                self._reset_best()
        return False

    def best(self) -> Optional[TestCase]:
        if len(self._queue) == 0:
            return None
        var k = 0
        for i in range(1, len(self._queue)):
            if self._queue[i].utility > self._queue[k].utility:
                k = i
        return self._queue[k].tc.copy()

    def _reset_best(mut self):
        self._best = 0
        for i in range(len(self._queue)):
            if i == 0 or self._queue[i].utility > self._best:
                self._best = self._queue[i].utility


struct SingletonPool[U: def(TestCase) -> Float64](SeedPool):
    """One test case, replaced by any better one: hill climbing, as in
    Targeted PBT. With the default `energy=-1`, it is mutated for ever
    (the paper's static singleton pool). Otherwise, once `energy`
    mutations of it in a row went unkept, the pool generates afresh
    until a better test case comes (the paper's dynamic monotonic
    singleton pool) or, with `resetting=True`, drops it and starts over
    (dynamic resetting)."""

    var utility: Self.U
    var energy: Int
    var resetting: Bool
    var _seed: Optional[_Seed]
    var _added: Int

    def __init__(
        out self,
        var utility: Self.U,
        *,
        energy: Int = -1,
        resetting: Bool = False,
    ) raises:
        _check_energy(energy)
        self.utility = utility^
        self.energy = energy
        self.resetting = resetting
        self._seed = None
        self._added = 0

    def __len__(self) -> Int:
        return 1 if self._seed else 0

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        if not self._seed or self._seed.value().energy == 0:
            return None
        return self._seed.value().tc.copy()

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        if tc.status() == Status.VALID:
            var u = self.utility(tc)
            if not self._seed or u > self._seed.value().utility:
                self._added += 1
                self._seed = _Seed(tc.copy(), u, self.energy, self._added)
                return True
        if (
            parent
            and self._seed
            and self._seed.value().energy > 0
            and _same(parent.value(), self._seed.value().tc)
        ):
            self._seed.value().energy -= 1
            if self._seed.value().energy == 0 and self.resetting:
                self._seed = None
        return False

    def best(self) -> Optional[TestCase]:
        if not self._seed:
            return None
        return self._seed.value().tc.copy()


# ===----------------------------------------------------------------------=== #
# The fuzz loop's pool
# ===----------------------------------------------------------------------=== #


struct _Entry(Copyable):
    """A corpus entry, with its features and how many of them (and of the
    `target` labels) it is the entry to keep for."""

    var result: Result
    var features: List[UInt64]
    var owns: Int
    var valid: Bool

    def __init__(out self, result: Result, var features: List[UInt64]):
        self.valid = result[].status == Status.VALID
        self.result = result
        self.features = features^
        self.owns = 0


comptime _INVALID_WEIGHT = 0.25
"""An invalid entry's weight as a parent, relative to a valid entry with
the same features."""

comptime _GENERATE_ONE_IN = 10
"""`CoveragePool.sample` generates afresh one time in this many."""

comptime _REWEIGH_EVERY = 256
"""Parent weights are recomputed after this many picks (feature
frequencies change with every test case), or when the corpus changes."""


struct CoveragePool(SeedPool):
    """The fuzz loop's pool (its corpus): the test cases worth mutating.
    Its feedback is coverage (`TestCase.features()`), so it takes no
    utility function.

    It keeps, for each feature, the simplest valid
    test case that covered it, for each `target` label, the valid test
    case with the best score, and for each `count` site, the valid test
    case with the highest count (PerfFuzz).

    As in Zest's validity fuzzing, an invalid test case (rejected by
    `assume` or a filter) that covers a feature no valid one has joins
    too, as a stepping stone: its features are often a step toward a
    valid test case that covers them. A valid test case covering the
    feature takes it over, and an invalid entry is mutated a quarter as
    often as a valid one with the same features.

    As in libFuzzer, a test case that covers only features already seen
    still joins the corpus if it is simpler than the entry kept for one
    of them, and an entry is dropped once it is kept for nothing. Parents
    are picked by the rarity of their features (libFuzzer's Entropic,
    simplified): an entry's weight is the sum over its features of
    1 / (the number of test cases that covered the feature), so entries
    that reach rarely covered features are mutated more often.

    With `energy=n`, each entry picked is mutated `n` times in a row
    before the next pick (the energy schedules of the paper's pools).
    The default, 1, picks for every mutation. Either way, one sample in
    ten generates afresh instead, without spending the energy.
    """

    var entries: List[_Entry]
    var owner: Dict[UInt64, Int]
    """The entry kept for each feature (an index into `entries`)."""
    var freq: Dict[UInt64, Int]
    """How many valid test cases covered each feature."""
    var invalid_freq: Dict[UInt64, Int]
    """How many invalid test cases covered each feature."""
    var seen: Int
    """Features covered by any test case, valid or not."""
    var best_score: Dict[String, Float64]
    """The best score seen for each `target` label."""
    var best_owner: Dict[String, Int]
    var max_count: Dict[UInt64, Int]
    """The highest count seen at each `count` site."""
    var count_owner: Dict[UInt64, Int]
    var raised: Int
    """How many times a count reached a new high."""
    var dropped: List[Result]
    """Entries dropped since the caller last cleared this (to delete from
    the database)."""
    var energy: Int
    """Mutations of each entry picked, in a row."""
    var _cumulative: List[Float64]
    var _picks: Int
    var _current: Int
    """The entry being mutated (an index into `entries`), or -1."""
    var _left: Int
    """Mutations of it left."""

    def __init__(out self, *, energy: Int) raises:
        """A pool that mutates each entry it picks `energy` times in a
        row."""
        if energy < 1:
            raise Error("InvalidArgument: energy must be positive")
        self = Self()
        self.energy = energy

    def __init__(out self):
        self.entries = List[_Entry]()
        self.owner = Dict[UInt64, Int]()
        self.freq = Dict[UInt64, Int]()
        self.invalid_freq = Dict[UInt64, Int]()
        self.seen = 0
        self.best_score = Dict[String, Float64]()
        self.best_owner = Dict[String, Int]()
        self.max_count = Dict[UInt64, Int]()
        self.count_owner = Dict[UInt64, Int]()
        self.raised = 0
        self.dropped = List[Result]()
        self.energy = 1
        self._cumulative = List[Float64]()
        self._picks = 0
        self._current = -1
        self._left = 0

    def __len__(self) -> Int:
        return len(self.entries)

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        """A parent picked by the rarity of its features (or the last one
        picked, while its energy lasts), or None (to generate afresh) one
        time in ten, or while the pool is empty."""
        if len(self.entries) == 0 or random.below(_GENERATE_ONE_IN) == 0:
            return None
        if self._current >= 0 and self._left > 0:
            self._left -= 1
        else:
            self._current = self.pick(random)
            self._left = self.energy - 1
        return TestCase(self.entries[self._current].result, String())

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        """`add(tc)`: keep `tc` if it covers a new feature, is simpler than
        the entry kept for one, or improves a target score or a count."""
        return self.add(tc.result)

    def best(self) -> Optional[TestCase]:
        """The entry kept for the most features (and target labels and
        count sites)."""
        if len(self.entries) == 0:
            return None
        var k = 0
        for i in range(1, len(self.entries)):
            if self.entries[i].owns > self.entries[k].owns:
                k = i
        return TestCase(self.entries[k].result, String())

    def add(mut self, r: Result) -> Bool:
        """Count `r`'s features, and keep `r` if it covers a new feature,
        is simpler than the entry kept for one, or improves a target
        score. An invalid `r` can only take features that no valid test
        case has covered."""
        var valid = r[].status == Status.VALID
        if not valid and r[].status != Status.INVALID:
            return False
        var features = List[UInt64]()
        var unique = Set[UInt64]()
        for f in test_case_features(r[]):
            if f not in unique:
                unique.add(f)
                features.append(f)
        var claims = List[UInt64]()
        for f in features:
            var n = self.freq.get(f, 0)
            if n == 0 and f not in self.invalid_freq:
                self.seen += 1
            if valid:
                self.freq[f] = n + 1
            else:
                self.invalid_freq[f] = self.invalid_freq.get(f, 0) + 1
                if n > 0:
                    continue  # a valid entry keeps it
            var o = self.owner.get(f)
            if (
                not o
                or valid
                and not self.entries[o.value()].valid
                or sort_key_less(
                    r[].nodes, self.entries[o.value()].result[].nodes
                )
            ):
                claims.append(f)
        var labels = List[String]()
        for item in r[].target_observations.items():
            if not valid:
                break
            var best = self.best_score.get(item.key)
            if not best or item.value > best.value():
                self.best_score[item.key] = item.value
                labels.append(item.key)
        # PerfFuzz: the test case with the highest count at each site (the
        # simplest, on a tie)
        var sites = List[UInt64]()
        for item in r[].counts.items():
            if not valid:
                break
            var best = self.max_count.get(item.key, 0)
            if item.value > best:
                self.max_count[item.key] = item.value
                self.raised += 1
                sites.append(item.key)
            elif item.value == best:
                var o = self.count_owner.get(item.key)
                if o and sort_key_less(
                    r[].nodes, self.entries[o.value()].result[].nodes
                ):
                    sites.append(item.key)
        if len(claims) == 0 and len(labels) == 0 and len(sites) == 0:
            return False
        var idx = len(self.entries)
        self.entries.append(_Entry(r, features^))
        var losers = List[Int]()
        for f in claims:
            var o = self.owner.get(f)
            if o:
                self.entries[o.value()].owns -= 1
                losers.append(o.value())
            self.owner[f] = idx
            self.entries[idx].owns += 1
        for label in labels:
            var o = self.best_owner.get(label)
            if o:
                self.entries[o.value()].owns -= 1
                losers.append(o.value())
            self.best_owner[label] = idx
            self.entries[idx].owns += 1
        for site in sites:
            var o = self.count_owner.get(site)
            if o:
                self.entries[o.value()].owns -= 1
                losers.append(o.value())
            self.count_owner[site] = idx
            self.entries[idx].owns += 1
        # drop the entries now kept for nothing, highest index first, so
        # that each removal moves only entries not yet looked at
        sort(losers)
        var i = len(losers) - 1
        while i >= 0:
            var k = losers[i]
            if (i == 0 or losers[i - 1] != k) and self.entries[k].owns == 0:
                self._remove(k)
            i -= 1
        self._cumulative.clear()
        return True

    def _remove(mut self, k: Int):
        """Drop entry `k`, moving the last entry into its place."""
        self.dropped.append(self.entries[k].result)
        var last = len(self.entries) - 1
        if self._current == k:
            self._current = -1
        elif self._current == last:
            self._current = k
        if k != last:
            self.entries[k] = self.entries[last].copy()
            for f in self.entries[k].features:
                if self.owner.get(f, -1) == last:
                    self.owner[f] = k
            var moved = List[String]()
            for item in self.best_owner.items():
                if item.value == last:
                    moved.append(item.key)
            for label in moved:
                self.best_owner[label] = k
            var moved_sites = List[UInt64]()
            for item in self.count_owner.items():
                if item.value == last:
                    moved_sites.append(item.key)
            for site in moved_sites:
                self.count_owner[site] = k
        _ = self.entries.pop()

    def pick(mut self, mut rnd: Random) -> Int:
        """The index of a parent to mutate, by the rarity of its
        features."""
        self._picks += 1
        if (
            len(self._cumulative) != len(self.entries)
            or self._picks >= _REWEIGH_EVERY
        ):
            self._reweigh()
        var total = self._cumulative[len(self._cumulative) - 1]
        var x = rnd.random() * total
        var lo = 0
        var hi = len(self._cumulative) - 1
        while lo < hi:
            var mid = (lo + hi) // 2
            if self._cumulative[mid] > x:
                hi = mid
            else:
                lo = mid + 1
        return lo

    def _reweigh(mut self):
        self._picks = 0
        self._cumulative.clear()
        var weights = List[Float64](capacity=len(self.entries))
        var sum = 0.0
        for e in self.entries:
            var w = 0.0
            if e.valid:
                for f in e.features:
                    w += 1.0 / Float64(self.freq.get(f, 1))
            else:
                for f in e.features:
                    w += 1.0 / Float64(
                        max(
                            self.freq.get(f, 0) + self.invalid_freq.get(f, 0), 1
                        )
                    )
                w *= _INVALID_WEIGHT
            weights.append(w)
            sum += w
        # an entry kept for a target score or a highest count gets an
        # average entry's weight per label or site, so hill climbing goes
        # on as coverage grows
        var mean = sum / Float64(max(len(self.entries), 1))
        if mean <= 0:
            mean = 1.0
        for item in self.best_owner.items():
            weights[item.value] += mean
        for item in self.count_owner.items():
            weights[item.value] += mean
        var acc = 0.0
        for w in weights:
            acc += max(w, mean * 1e-3)
            self._cumulative.append(acc)
