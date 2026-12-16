# The runner kit

The parts for writing a runner of your own (see [Write your own
runner](../how-to/runners.md)), after "Programmable Property-Based
Testing" (Keles et al., ICFP 2026). All are exported from `proptest`.

## `Session`

```mojo-sig
Session[F](test: F, settings: Settings = Settings())   # F: def(mut ConjectureData) raises
```

A test that draws its own data, as with `given_data`, and the engine
state for running it: the seed and random source, the cache, the data
tree, the database, and the failures found. Its name in reports, and the
default database key, is the call site. The session owns the test.

On every test case it runs, a session caches it, records it in the data
tree, keeps the simplest failure for each origin (saving it to the
database), learns the constants the test compares with, and raises
`Flaky` or `FlakyStrategyDefinition` when the same choices behave
differently. It runs no health checks, targeting phases or workers, and
ignores `max_examples`. `deadline`, `fork` and `timeout` apply to each
test case.

### Running test cases

```mojo-sig
session.generate() -> TestCase
session.simplest() -> TestCase
session.run(choices: Choices, *, extend: Int = 0) -> TestCase
session.run(mutation: Mutation) -> TestCase
```

| Method | Runs |
|---|---|
| `generate()` | A test case drawn afresh: random choices after a prefix no earlier test case started with. Once `exhausted()`, the choices are all random and may repeat. |
| `simplest()` | The simplest choices. |
| `run(choices)` | The given choices, or the cached result. A choice the draw doesn't allow is replaced by one it does. A test that draws past the end overruns, unless `extend` is positive (up to that many random choices drawn past the end) or negative (any number). |
| `run(mutation)` | A mutation. If it changed only values, each value goes to the draw that its position's value went to in the parent, even if a changed length or branch moves the draws (execution indexing). Otherwise, as `run(choices)` with random choices past the end. |

### Making candidates

```mojo-sig
session.mutate(parent: TestCase, donor: Optional[TestCase] = None) -> Mutation
```

A variant of `parent`, as the fuzz loop makes them. It replaces runs of
values: redrawn, set to a boundary, or overwritten in part. It
substitutes values from the test's comparisons or the dictionary. Then
it may delete, duplicate or cut off a span, or replace one with a span
of the same label from `donor` (by default, `parent` itself).

### Failures

```mojo-sig
session.shrink(failure: TestCase, *, max_calls: Int = -1) -> TestCase
session.failures() -> List[TestCase]
session.report() -> RunReport
session.raise_failures()
session.reuse()
```

| Method | Description |
|---|---|
| `shrink(failure)` | The simplest failure of the same origin that the integrated shrinker finds, in at most `max_calls` test cases if that isn't negative. Raises `InvalidArgument` for a test case that didn't fail. |
| `failures()` | The simplest failure so far for each origin, in the order the origins were found, saved failures that still fail among them. |
| `report()` | Shrinks the failures (as `phases` and `report_multiple_bugs` say), replays each with its notes, and returns the [`RunReport`](api.md#runreport), as `run_test` does. |
| `raise_failures()` | `report()`, then raises the failures as `given` does. Does nothing if there are none, unless test cases ran and none was valid: then it raises `Unsatisfiable`, as `given` does. |
| `reuse()` | Replays the failures saved in the database now, and deletes those that no longer fail. A session does this by itself before the first test case it runs, or the first report (unless `Phases(reuse=False)`), so this is needed only to replay them earlier. |

### State

| Member | Description |
|---|---|
| `random: Random` | A random source for the runner's own decisions, derived from the seed, separate from the one that generates test cases. |
| `name()` | The name in reports: the call site. |
| `seed()` | The seed. |
| `calls()` | Test cases run, not counting answers from the cache. |
| `valid()`, `invalid()` | Test cases run to completion, and rejected. |
| `exhausted()` | Whether every test case the test can tell apart has run. |

## `TestCase`

```mojo-sig
struct TestCase(ImplicitlyCopyable, Writable)
```

A test case that has run: its choices and what happened. It is cheap to
copy, and prints as `TestCase(STATUS, [choices])`.

| Method | Description |
|---|---|
| `status() -> Status` | `Status.VALID`, `INVALID` (rejected by `assume` or a filter), `OVERRUN` (out of choices, or too large) or `INTERESTING` (failed). |
| `failed() -> Bool` | Whether the status is `INTERESTING`. |
| `origin() -> String` | Which bug a failure is: the `file:line:col: Kind` its error came from. Empty unless it failed. |
| `error() -> String` | The error a failure raised. Empty unless it failed. |
| `choices() -> Choices` | The choice sequence. |
| `size() -> Int` | The number of choices. |
| `simpler_than(other) -> Bool` | Whether it comes before `other` in the shrinker's order: fewer choices, then simpler ones. |
| `features() -> List[UInt64]` | What it covered, as hashes: each pair of a strategy and the strategy that drew it (with a bucketed count), each event and `feature`, and how close each comparison with a `Traced` value came to equality. The fuzz loop's coverage. |
| `score(label="") -> Optional[Float64]` | The score the test reported with `data.target(score, label)`. |
| `events() -> List[String]` | The events it recorded (`data.event`). |

## `Mutation`

```mojo-sig
struct Mutation(Copyable)
```

A variant of a test case's choices, from `Session.mutate`. Its fields:
`choices: Choices`; `by_key: Bool`, true if only values changed, so that
`run` replays it by execution index; and `parent: TestCase`.

## Choices

```mojo-sig
comptime Choices = List[ChoiceValue]
ChoiceValue(integer=Int128(...))
ChoiceValue(float=Float64(...))
ChoiceValue(boolean=True)
ChoiceValue(bytes=List[UInt32](...))
ChoiceValue(string=List[UInt32](...))   # code points
```

A choice sequence and one choice: an integer, float, boolean, byte
string or string. A choice's value is in `i` (an integer, or 0 or 1 for
a boolean), `f` or `seq` (bytes, or code points). Strategies turn
choices into values. For example, `integers` and `booleans` draw one
choice each, and `lists` usually draws a boolean ("one more?") before
each element and a `False` after the last.

## `Random`

```mojo-sig
Random(seed: UInt64)
```

A xoshiro256** generator: `random()` (a `Float64` in [0, 1)),
`below(n)`, `randint(lo, hi)` (inclusive), `coin(p)`, `next_u64()`.

## Seed pools

```mojo-sig
trait SeedPool(Deinitable, Movable, Sized):
    def sample(mut self, mut random: Random) -> Optional[TestCase]
    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool
    def best(self) -> Optional[TestCase]
```

Which test cases to mutate, and when to generate afresh. `sample` returns
a parent to mutate, or `None` to generate. `offer` hands the pool a test
case that has run, with its parent (`None` if it was generated), and
returns whether the pool kept it; a pool that doesn't keep it may spend
the parent's energy. `best` is the most promising test case in the pool.

```mojo-sig
HeapPool[U](utility: U, *, energy: Int = 100)                     # U: def(TestCase) -> Float64
QueuePool[U](utility: U, *, energy: Int = 100, lifo: Bool = False)
SingletonPool[U](utility: U, *, energy: Int = -1, resetting: Bool = False)
CoveragePool()
CoveragePool(*, energy: Int)
```

`HeapPool`, `QueuePool` and `SingletonPool` keep a valid test case if its
utility beats the best in the pool. A kept test case's *energy* is how
many of its mutations in a row may go unkept before the pool gives up on
it. They never keep an invalid test case, and generate afresh only while
they have nothing to mutate (or, for a singleton, once its energy runs
out). Energy must be positive, or -1 for no limit.

| Pool | Behavior |
|---|---|
| `HeapPool` | Mutates the best until its energy runs out, then drops it and mutates the next best. |
| `QueuePool` | Mutates the oldest, which then goes to the back, and drops it when its energy runs out. With `lifo=True`, mutates the newest. |
| `SingletonPool` | One test case, replaced by any better one. With no energy, mutated for ever (hill climbing). With `energy`, generates afresh once it runs out, until a better test case comes; with `resetting=True` too, drops it and starts over. |
| `CoveragePool` | The fuzz loop's corpus. It keeps the simplest test case for each feature (`TestCase.features()`), the best for each `target` label and the highest for each `count` site. It keeps an invalid test case that covers a feature no valid one has. It picks parents by the rarity of their features, and generates afresh one time in ten. With `energy=n`, it mutates each entry it picks `n` times in a row. |
