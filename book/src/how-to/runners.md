# Write your own runner

`given`, `run_test` and `fuzz` are *runners*: loops that generate test
cases, run them, mutate the promising ones, and shrink and report the
failures. Each is a fixed design. When you want a different one (a
search that uses feedback the built-in loops ignore, a time budget of
your own, or a comparison of search strategies), write the loop
yourself with the *runner kit*: a `Session`, which runs test cases, and
a *seed pool*, which chooses what to mutate. The kit follows
"Programmable Property-Based Testing" (Keles et al., ICFP 2026).

## A QuickCheck loop

A `Session` takes a test that draws its own data, as `given_data` does.
`generate()` runs one test case drawn afresh, and `raise_failures()`
shrinks the failures found, replays them, and raises as `given` does:

```mojo
from proptest import Session, Settings, ConjectureData, integers, lists


def main() raises:
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 1000)), "xs")
        if len(xs) > 1 and xs[0] > xs[1]:
            raise Error("not sorted")

    var s = Session(prop, Settings(database=None))
    for _ in range(100):
        if s.generate().failed():
            break
    try:
        s.raise_failures()
    except e:
        print(e)
```

```text
Falsifying example (runners.mojo:10:20):
    Draw 1 (xs): [1, 0]
not sorted
```

The loop decides how many test cases to run and when to stop:
`max_examples` doesn't apply. A session runs no health checks,
targeting phases or workers either. Those belong to `given`'s loop.

## Test cases are choice sequences

Every test case is a *choice sequence*: the values its draws chose, in
order, which replay to the same input. A `TestCase` holds the choices
and what happened. You can edit the choices and run them again:

```mojo
from proptest import (
    Session,
    Settings,
    ConjectureData,
    ChoiceValue,
    integers,
)


def main() raises:
    def prop(mut data: ConjectureData) raises:
        var x = data.draw(integers(0, 1000), "x")
        var y = data.draw(integers(0, 1000), "y")
        if x + y > 1500:
            raise Error(String("too big: ", x + y))

    var s = Session(prop, Settings(database=None, seed=UInt64(1)))
    var tc = s.generate()
    print(tc)
    var choices = tc.choices()
    choices[0] = ChoiceValue(integer=1000)
    choices[1] = ChoiceValue(integer=900)
    var edited = s.run(choices)
    print(edited, edited.error())
    print(s.simplest())
    var small = s.shrink(edited)
    print(small, small.error())
```

```text
TestCase(VALID, [186, 260])
TestCase(INTERESTING, [1000, 900]) too big: 1900
TestCase(VALID, [0, 0])
TestCase(INTERESTING, [501, 1000]) too big: 1501
```

- `run(choices)` replays a choice sequence. A choice that the draw
  doesn't allow is replaced by one it does, and a test that draws past
  the end overruns (`Status.OVERRUN`), unless `extend` lets it draw
  more at random.
- `simplest()` runs the simplest choices.
- `shrink(failure)` shrinks a failure with the integrated shrinker, as
  `given` does. The result is the simplest failure it finds, which isn't
  always the smallest input: here it is the smallest `x`.
- A test case's `status()` is `VALID`, `INVALID` (rejected by `assume`
  or a filter), `OVERRUN` or `INTERESTING` (failed).

The session caches what it runs, so running the same choices again
doesn't call the test.

## Mutate the promising test cases

Generation alone rarely finds bugs that need extreme inputs. In this
test, the sum of up to ten numbers must pass 9000; generating afresh
didn't find it in 20,000 test cases, for any of seeds 1 to 5. A
feedback-guided runner mutates the test cases that came closest. The
test reports how close with `data.target(score, label)`, and a
`HeapPool` keeps the test cases with the best score:

```mojo
from proptest import (
    Session,
    Settings,
    ConjectureData,
    TestCase,
    HeapPool,
    SeedPool,
    integers,
    lists,
)


def big_sum(mut data: ConjectureData) raises:
    var xs = data.draw(lists(integers(0, 1000), max_size=10), "xs")
    var total = 0
    for x in xs:
        total += x
    data.target(Float64(total), "sum")
    if total > 9000:
        raise Error(String("sum is ", total))


def by_sum(tc: TestCase) -> Float64:
    return tc.score("sum").or_else(0.0)


def pool_runner[
    P: SeedPool, F: def(mut ConjectureData) raises
](var test: F, var pool: P, max_calls: Int) raises:
    var s = Session(test^, Settings(database=None, seed=UInt64(1)))
    while s.calls() < max_calls:
        var parent = pool.sample(s.random)
        var tc = s.run(s.mutate(parent.value())) if parent else s.generate()
        if tc.failed():
            break
        _ = pool.offer(tc, parent)
    print(s.calls(), "test cases")
    s.raise_failures()


def main():
    try:
        pool_runner(big_sum, HeapPool(by_sum, energy=20), 20_000)
    except e:
        print(e)
```

```text
1231 test cases
Falsifying example (runners.mojo:30:20):
    Draw 1 (xs): [1, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000]
sum is 9001
```

Each turn, the pool either names a parent (`sample`) or returns `None`
to generate afresh. `mutate(parent)` makes a variant of the parent's
choices, as the fuzz loop does: runs of values redrawn, set to
boundaries or overwritten, spans deleted, duplicated or cut off. Then
the pool hears how the test case went (`offer`). A heap pool keeps a
valid test case whose utility, here its score, beats the best it has.
It mutates its best test case until `energy` mutations in a row fail to
improve on it, then drops it and goes to the next best.

The runner is generic over the test and the pool, so the same loop runs
every pool. `s.random` is a random source for the runner's own
decisions, separate from the one that generates test cases.

## Choose a seed pool

| Pool | Behavior |
|---|---|
| `HeapPool(utility, energy=100)` | Mutates the best test case until its energy runs out, then the next best |
| `QueuePool(utility, energy=100)` | Mutates the oldest, which then goes to the back of the queue; with `lifo=True`, the newest |
| `SingletonPool(utility)` | Hill climbing: one test case, mutated for ever, replaced by any better one |
| `SingletonPool(utility, energy=n)` | Generates afresh once the energy runs out, until a better test case comes; with `resetting=True`, starts over |
| `CoveragePool()` | The fuzz loop's corpus: keeps the test cases that covered something new, and needs no utility |

Some guidance, from the paper's study and from proptest's ETNA
benchmarks (`docs/etna.md` in the repository):

- The heap pool is the most consistent. Its energy matters: on the
  benchmarks' red-black trees, raising it from 100 to 1000 solved four
  more tasks.
- The pools keep only valid test cases. If almost every input is
  rejected by `assume`, they can't start climbing until a valid one
  turns up.
- A static singleton never lets go of its test case, so it can get
  stuck at a local maximum.
- A utility can be anything computed from a `TestCase`: a score
  (`score(label)`), the number of choices (`size()`), the features
  covered (`features()`) or the events (`events()`).

## Write a seed pool

A pool is any struct that implements `SeedPool`: `sample`, `offer`,
`best` and `__len__`. This one mutates the best test case so far, but
generates afresh one time in ten:

```mojo
from proptest import (
    Session,
    Settings,
    ConjectureData,
    TestCase,
    SeedPool,
    Random,
    Status,
    integers,
    lists,
)


def sum_of(tc: Optional[TestCase]) -> Float64:
    return tc.value().score("sum").or_else(0.0) if tc else -1.0


struct GreedyPool(SeedPool):
    var top: Optional[TestCase]

    def __init__(out self):
        self.top = None

    def __len__(self) -> Int:
        return 1 if self.top else 0

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        if random.below(10) == 0:
            return None
        return self.top

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        if tc.status() != Status.VALID or sum_of(tc) <= sum_of(self.top):
            return False
        self.top = tc
        return True

    def best(self) -> Optional[TestCase]:
        return self.top


def main() raises:
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 1000), max_size=10), "xs")
        var total = 0
        for x in xs:
            total += x
        data.target(Float64(total), "sum")
        if total > 9000:
            raise Error(String("sum is ", total))

    var s = Session(prop, Settings(database=None, seed=UInt64(1)))
    var pool = GreedyPool()
    while s.calls() < 20_000:
        var parent = pool.sample(s.random)
        var tc = s.run(s.mutate(parent.value())) if parent else s.generate()
        if tc.failed():
            break
        _ = pool.offer(tc, parent)
    print(s.calls(), "test cases,", len(s.failures()), "failure")
```

```text
227 test cases, 1 failure
```

## What a session does for you

On every test case it runs, a session does what `given`'s engine does:

- It caches the test case, and records it in the data tree, so that
  `generate()` starts each test case with choices no earlier one made.
- It keeps the simplest failure for each distinct bug (`failures()`),
  and saves failures to the example database, if there is one.
- Before the first test case it runs, or the first report, it replays
  the failures saved by earlier runs, as `given` does. Those that still
  fail are in `failures()` from the start, and `raise_failures()`
  reports them even if the loop never finds them again; those that no
  longer fail are deleted. A loop that should stop on a failure can
  check `failures()` before it starts.
- It learns the constants the test compares with, for mutations.
- It raises `Flaky` or `FlakyStrategyDefinition` when the same choices
  behave differently.

These settings apply: `seed`, `database`, `deadline`, `fork`,
`timeout`, and `phases`: whether to replay saved failures (`reuse`)
and, when reporting, whether to shrink and explain. So does
`report_multiple_bugs`.

## Tips

- Check a time budget in the loop, between test cases, never inside the
  test. A test whose outcome depends on the clock is flaky, and the
  session reports it.
- Stop when `s.exhausted()` is true: every test case the test can tell
  apart has run, and `generate()` can only repeat them.
- `report()` returns a `RunReport` in place of raising, as `run_test`
  does.
- The session owns the test, so whatever the test captures stays alive
  as long as the session.

See [The runner kit](../reference/runners.md) for the full API.
