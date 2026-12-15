# Test code that is random on purpose

Some code makes random choices by design: a skip list picks the height
of each node, a Bloom filter hashes with seeded functions, a sketch
estimates a count, a retry loop waits a random time. Some properties of
such code hold whatever the random choices are; others hold only on
average. A Bloom filter never misses a key it holds, but it reports a
key it doesn't hold (a false positive) at some rate, and the rate, not
any one lookup, is what the code promises.

This page tests both kinds of property on a Bloom filter. The second
kind uses a statistical test from QuickCheck's `checkCoverage`, which
does what statistical model checking does with a property (as in
Aichernig and Schumi, "Statistical Model Checking Meets Property-Based
Testing", ICST 2017).

## Properties that always hold: draw the seed

Give the code its seed from the test, like any other input. Then a
failure comes with the seed that caused it, replays from the database,
and shrinks:

```mojo
~from proptest import *
~
~
def mix(x: UInt64) -> UInt64:
    """SplitMix64's output function: scrambles the bits of `x`."""
    var z = x
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
    return z ^ (z >> 31)


struct BloomFilter:
    """A set that may report a key it doesn't hold (a false positive), but
    never misses one it does. Its `k` hash functions are seeded."""

    var bits: List[Bool]
    var k: Int
    var seed: UInt64

    def __init__(out self, m: Int, k: Int, seed: UInt64):
        self.bits = List[Bool](length=m, fill=False)
        self.k = k
        self.seed = seed

    def _bit(self, key: UInt64, i: Int) -> Int:
        var h = mix(key ^ mix(self.seed + UInt64(i)))
        return Int(h % UInt64(len(self.bits)))

    def add(mut self, key: UInt64):
        for i in range(self.k):
            self.bits[self._bit(key, i)] = True

    def might_contain(self, key: UInt64) -> Bool:
        for i in range(self.k):
            if not self.bits[self._bit(key, i)]:
                return False
        return True


def main() raises:
    def no_false_negatives(keys: List[Int], seed: Int) raises:
        var f = BloomFilter(1024, 3, UInt64(seed))
        for key in keys:
            f.add(UInt64(key))
        for key in keys:
            if not f.might_contain(UInt64(key)):
                fail(String("lost key ", key))

    given(lists(integers()), integers(), no_false_negatives)
```

A failure would report the seed along with the keys, and replaying the
test with that seed makes the same random choices.

## Properties that hold on average: `cover` and `check_coverage`

With 100 keys in 1024 bits and 3 hash functions, a key that isn't in the
filter is reported with probability about 1.6%. An assertion on one
lookup fails 1.6% of the time; an assertion on a rate measured over a
few lookups fails at some other rate. Instead, make each test case one
trial, and require a share of trials with `data.cover` (`mix` and
`BloomFilter` are as above):

```mojo
~from proptest import *
~
~
~def mix(x: UInt64) -> UInt64:
~    """SplitMix64's output function: scrambles the bits of `x`."""
~    var z = x
~    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
~    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
~    return z ^ (z >> 31)
~
~
struct SplitMix:
    """A small random number generator (SplitMix64)."""

    var state: UInt64

    def __init__(out self, seed: UInt64):
        self.state = seed

    def next(mut self) -> UInt64:
        self.state += 0x9E3779B97F4A7C15
        return mix(self.state)
~
~
~struct BloomFilter:
~    """A set that may report a key it doesn't hold (a false positive), but
~    never misses one it does. Its `k` hash functions are seeded."""
~
~    var bits: List[Bool]
~    var k: Int
~    var seed: UInt64
~
~    def __init__(out self, m: Int, k: Int, seed: UInt64):
~        self.bits = List[Bool](length=m, fill=False)
~        self.k = k
~        self.seed = seed
~
~    def _bit(self, key: UInt64, i: Int) -> Int:
~        var h = mix(key ^ mix(self.seed + UInt64(i)))
~        return Int(h % UInt64(len(self.bits)))
~
~    def add(mut self, key: UInt64):
~        for i in range(self.k):
~            self.bits[self._bit(key, i)] = True
~
~    def might_contain(self, key: UInt64) -> Bool:
~        for i in range(self.k):
~            if not self.bits[self._bit(key, i)]:
~                return False
~        return True


def main() raises:
    def few_false_positives(mut data: ConjectureData) raises:
        # proptest draws the seed; the code's own generator does the rest
        var rng = SplitMix(UInt64(data.draw(integers(0, Int.max), "seed")))
        var f = BloomFilter(1024, 3, rng.next())
        for _ in range(100):
            f.add(rng.next())
        var absent = rng.next()  # 64 random bits: not one of the 100 keys
        data.cover(98, not f.might_contain(absent), "no false positive")

    given_data(
        few_false_positives,
        Settings(
            database=None,
            check_coverage=Confidence(tolerance=0.99),
            show_statistics=True,
        ),
    )
```

```text
proptest statistics for bloom.mojo:63:15:
  - 6400 passing, 0 invalid and 0 overrun examples (generate phase)
  - Coverage:
    * 98.34% no false positive (required 98.0%)
  - Stopped because check_coverage reached a verdict
```

With `Settings(check_coverage=Confidence(...))`, proptest tests the
requirement statistically, as described in
[Check the distribution of inputs](coverage.md#make-it-a-failure-check_coverage):
it keeps generating test cases past `max_examples` until it is confident
either that the share is at least `tolerance` × 98% (a pass) or that it
is below 98% (a failure). Each conclusion is wrong with probability
about `1 / certainty`, one in a billion by default. A true share between
the two bounds, here between 97.02% and 98%, can go either way, so
require a little less than the code should achieve, and use `tolerance`
to say how much less you would still accept.

Here the true share is about 98.4%, close to the requirement, so it took
thousands of test cases to be sure (6,400 in this run; the number
varies with the seed). A filter whose hash functions all pick the same
bit has a false positive rate of about 9%, and fails after a few hundred:

```mojo
~from proptest import *
~
~
~def mix(x: UInt64) -> UInt64:
~    """SplitMix64's output function: scrambles the bits of `x`."""
~    var z = x
~    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
~    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
~    return z ^ (z >> 31)
~
~
~struct SplitMix:
~    """A small random number generator (SplitMix64)."""
~
~    var state: UInt64
~
~    def __init__(out self, seed: UInt64):
~        self.state = seed
~
~    def next(mut self) -> UInt64:
~        self.state += 0x9E3779B97F4A7C15
~        return mix(self.state)
~
~
~struct BloomFilter:
~    """A set that may report a key it doesn't hold (a false positive), but
~    never misses one it does. Its `k` hash functions are seeded."""
~
~    var bits: List[Bool]
~    var k: Int
~    var seed: UInt64
~
~    def __init__(out self, m: Int, k: Int, seed: UInt64):
~        self.bits = List[Bool](length=m, fill=False)
~        self.k = k
~        self.seed = seed
~
    def _bit(self, key: UInt64, i: Int) -> Int:
        var h = mix(key ^ self.seed)  # BUG: the same bit for every i
        return Int(h % UInt64(len(self.bits)))
~
~    def add(mut self, key: UInt64):
~        for i in range(self.k):
~            self.bits[self._bit(key, i)] = True
~
~    def might_contain(self, key: UInt64) -> Bool:
~        for i in range(self.k):
~            if not self.bits[self._bit(key, i)]:
~                return False
~        return True
~
~
~def main() raises:
~    def few_false_positives(mut data: ConjectureData) raises:
~        # proptest draws the seed; the code's own generator does the rest
~        var rng = SplitMix(UInt64(data.draw(integers(0, Int.max), "seed")))
~        var f = BloomFilter(1024, 3, rng.next())
~        for _ in range(100):
~            f.add(rng.next())
~        var absent = rng.next()  # 64 random bits: not one of the 100 keys
~        data.cover(98, not f.might_contain(absent), "no false positive")
~
~    try:
~        given_data(
~            few_false_positives,
~            Settings(
~                database=None,
~                check_coverage=Confidence(tolerance=0.99),
~                show_statistics=True,
~            ),
~        )
~    except e:
~        print(e)
```

```text
proptest statistics for bloom.mojo:64:19:
  - 200 passing, 0 invalid and 0 overrun examples (generate phase)
  - Coverage:
    * 89.50% no false positive (required 98.0%)
  - Stopped because check_coverage reached a verdict
Insufficient coverage (bloom.mojo:64:19):
    only 89.50% no false positive (in 200 examples), but expected 98.0%
```

The failure has no example to shrink: no single test case is wrong, only
the rate.

## Draw only the seed

proptest's choices are not a fair sample. It favors small values and
boundaries, makes test cases by mutating earlier ones, and skips
duplicates. That finds bugs faster, but it would skew a rate measured
over the choices. So in a test of a rate, draw only a seed from proptest
and let the code's own generator, seeded with it, make every other
random choice, as `few_false_positives` does with `SplitMix`. Each test
case is then an independent trial, and the share `cover` reports is an
estimate of the true probability.

This also holds for the inputs: the 100 keys and the absent key come
from the generator, not from `lists(integers())`, whose small and
repeated values would make the measured rate that of an unusual set of
keys.

## Estimate a rate

To measure a rate rather than test it, leave out `check_coverage` and
set `max_examples` to the number of trials. `show_statistics` prints the
share:

```mojo
~from proptest import *
~
~
~def mix(x: UInt64) -> UInt64:
~    """SplitMix64's output function: scrambles the bits of `x`."""
~    var z = x
~    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
~    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
~    return z ^ (z >> 31)
~
~
~struct SplitMix:
~    """A small random number generator (SplitMix64)."""
~
~    var state: UInt64
~
~    def __init__(out self, seed: UInt64):
~        self.state = seed
~
~    def next(mut self) -> UInt64:
~        self.state += 0x9E3779B97F4A7C15
~        return mix(self.state)
~
~
~struct BloomFilter:
~    """A set that may report a key it doesn't hold (a false positive), but
~    never misses one it does. Its `k` hash functions are seeded."""
~
~    var bits: List[Bool]
~    var k: Int
~    var seed: UInt64
~
~    def __init__(out self, m: Int, k: Int, seed: UInt64):
~        self.bits = List[Bool](length=m, fill=False)
~        self.k = k
~        self.seed = seed
~
~    def _bit(self, key: UInt64, i: Int) -> Int:
~        var h = mix(key ^ mix(self.seed + UInt64(i)))
~        return Int(h % UInt64(len(self.bits)))
~
~    def add(mut self, key: UInt64):
~        for i in range(self.k):
~            self.bits[self._bit(key, i)] = True
~
~    def might_contain(self, key: UInt64) -> Bool:
~        for i in range(self.k):
~            if not self.bits[self._bit(key, i)]:
~                return False
~        return True
~
~
def main() raises:
    def few_false_positives(mut data: ConjectureData) raises:
        # proptest draws the seed; the code's own generator does the rest
        var rng = SplitMix(UInt64(data.draw(integers(0, Int.max), "seed")))
        var f = BloomFilter(1024, 3, rng.next())
        for _ in range(100):
            f.add(rng.next())
        var absent = rng.next()  # 64 random bits: not one of the 100 keys
        data.cover(98, not f.might_contain(absent), "no false positive")

    given_data(
        few_false_positives,
        Settings(database=None, max_examples=20_000, show_statistics=True),
    )
```

```text
proptest statistics for bloom.mojo:63:15:
  - 19999 passing, 0 invalid and 0 overrun examples (generate phase)
  - Coverage:
    * 98.36% no false positive (required 98.0%)
  - Stopped because Settings.max_examples=20000
```

With `n` trials, the measured share is within `ε` of the true one with
probability at least `1 - δ` when `n ≥ ln(2/δ) / (2ε²)` (the
Chernoff-Hoeffding bound): 18,445 trials for `ε = 0.01` and
`δ = 0.05`, so the 20,000 above are enough. Without `check_coverage`,
an unmet requirement only prints a warning.

## Keep each trial cheap

A statistical test needs hundreds to tens of thousands of test cases,
more the closer the true share is to the requirement. Make each test
case one small trial, build the test (`mojo build`) rather than running
it with `mojo run`, and leave out `fork=True`, which costs a process per
test case.
