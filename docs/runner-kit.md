# Draft: a runner kit over choice sequences

Status: **draft for review** (2026-12-07). Nothing here is implemented.

This is direction 2 of the plan taken from "Programmable Property-Based
Testing" (Keles, Frank, Mert, Goldstein, Lampropoulos; ICFP 2026). The
paper's point is that a property runner (the loop that generates, runs,
mutates, shrinks and reports) should be user code built from reusable
parts, not a fixed loop inside the framework. It shows QuickCheck-style,
coverage-guided, targeted, combinatorial and parallel runners, each a
few dozen lines on the same parts. It also uses them to compare designs:
for example, it compares six seed pools on ETNA's IFC workload, and a
heap pool was the only consistent one.

proptest already has these parts, inside `ConjectureRunner`, `Shrinker`
and the fuzz loop's `_Fuzzer`. The kit exposes them, so that a user (or
`tools/etna`) can write a runner in a few lines without forking the
engine.

## What the paper's design becomes here

The paper reifies properties as data ("deferred binding abstract
syntax"), so that a runner can generate, mutate and shrink a property's
inputs without knowing their types. proptest doesn't need that. Every
input is already a **choice sequence**: the values a test case drew,
which replay to the same input. Generating, mutating and shrinking all
work on choice sequences, and the strategies turn them into values. So:

| Paper | proptest kit |
|---|---|
| `gen cprop size` | `session.generate()`: a fresh test case |
| `mutate cprop seed` | `session.mutate(parent)`: a variant of a test case's choices |
| `run cprop input` / `instrumentedRun` | `session.run(choices)` → a `TestCase`, with its status and feedback |
| feedback `F` | `TestCase.features()` (span edges, events, `feature`, comparisons), `TestCase.score(label)` (`target`), or anything the test records |
| `shrinker` | `session.shrink(case)`: the integrated shrinker |
| `print` | `session.report(name)` / `session.raise_failures(name)` |
| `SeedPool` (`mkPool`, `invest`, `revise`, `sample`, `best`) | the `SeedPool` trait, with heap, FIFO and singleton pools, and the fuzz loop's corpus |

What stays out of this design is a typed property object. A typed
`Property[Args]` would put a type parameter on every runner, and with
it a copy of the engine per test, which AGENTS.md rules out (the engine
compiles once per file because the test function is type-erased). The
kit keeps that rule. A `Session` holds a type-erased `TestFunction`, so
only the user's loop is generic, and a loop is small.

## The API

A new public module, `proptest/runners.mojo`, re-exported from
`proptest`:

```mojo
struct Session(Movable):
    """A test function, and the engine state for running it: the seed and
    random source, the cache, the data tree, the database, and the
    failures found. Owns a `ConjectureRunner`."""

    def __init__[F: def(mut ConjectureData) raises](
        out self, var test: F, settings: Settings = Settings()
    )

    # -- running test cases
    def generate(mut self) raises -> TestCase
        """A test case drawn afresh: random choices, avoiding a prefix
        already explored (the data tree's novel prefix)."""
    def simplest(mut self) raises -> TestCase
        """The test case made of the simplest choices."""
    def run(mut self, choices: Choices, *, extend: Int = 0) raises -> TestCase
        """Replay `choices` (cached). With `extend > 0`, up to that many
        random choices are drawn past their end; with `extend < 0`, any
        number."""
    def run(mut self, mutation: Mutation) raises -> TestCase
        """Run a mutation: by execution index if it only changes values,
        so that each value goes to the draw its parent's value went to."""

    # -- making candidates
    def mutate(
        mut self, parent: TestCase, donor: Optional[TestCase] = None
    ) -> Mutation
        """The fuzz loop's mutator: havoc (runs of values replaced),
        dictionary and comparison-operand substitution, then maybe a span
        deleted, duplicated, cut off, or spliced in from `donor`."""

    # -- after a failure
    def shrink(mut self, case: TestCase, *, max_calls: Int = -1) raises -> TestCase
        """Shrink a failing test case with the integrated shrinker
        (`Shrinker`), keeping its origin. Returns the smallest found."""
    def failures(self) -> List[TestCase]
        """The simplest failing test case found per origin, so far."""
    def report(mut self, name: String) raises -> RunReport
        """Shrink every failure (unless `Settings.phases` says not to),
        replay each shrunk one with notes, and return the report, as
        `run_test` does."""
    def raise_failures(mut self, name: String) raises
        """`report`, then raise the failures as `given` does."""

    # -- state
    def reuse(mut self) raises
        """Replay the failures saved in the database, as `given` does
        first."""
    def calls(self) -> Int
    def valid(self) -> Int
    def invalid(self) -> Int
    def exhausted(self) -> Bool
        """Every test case the data tree can tell apart has been run."""
    var random: Random
        """The session's random source, for the loop's own decisions,
        derived from `Settings.seed`."""


struct TestCase(Copyable):
    """A finished test case: a `Result` (shared, so cheap to copy)."""
    def status(self) -> Status          # VALID, INVALID, OVERRUN, INTERESTING
    def failed(self) -> Bool            # status == INTERESTING
    def origin(self) -> String          # the failure's `file:line:col: Kind`
    def error(self) -> String           # the message it raised
    def choices(self) -> Choices
    def size(self) -> Int               # number of choices
    def simpler_than(self, other: TestCase) -> Bool   # the shrink order
    def features(self) -> List[UInt64]  # what the fuzz loop's corpus keys on
    def score(self, label: String) -> Optional[Float64]  # a `target` observation
    def events(self) -> List[String]


struct Mutation(Copyable):
    var choices: Choices
    var by_key: Bool
    """Only values changed: run by execution index (see AGENTS.md)."""
    var parent: TestCase


comptime Choices = List[ChoiceValue]
"""Exposed so that runners can edit choice sequences (thinning,
external shrinkers). `ChoiceValue` becomes public."""
```

What `Session` does on every run, as the engine does now:
- It counts the test case.
- It records the test case in the data tree.
- It caches it.
- It keeps the simplest failure per origin and saves failures to the
  database.
- It learns comparison constants.
- It raises `FlakyStrategyDefinition` or `Flaky` when the same choices
  behave differently.

It doesn't run health checks, targeting phases, statistics or workers;
those belong to the built-in loops. `Settings.fork` and `timeout` still
apply to each test case, since they live in `ConjectureRunner.execute`.

### Seed pools

```mojo
trait SeedPool:
    """Which test cases to mutate, and when to generate afresh instead
    (the paper's `SeedPool`). Runners are generic over the pool; the pool
    never sees the test function."""

    def sample(mut self, mut random: Random) -> Optional[TestCase]
        """A parent to mutate, or None to generate a test case afresh."""
    def offer(mut self, case: TestCase, parent: Optional[TestCase]) -> Bool
        """Consider a test case just run (mutated from `parent`, or
        generated if None). Returns whether it was kept. A pool that
        doesn't keep it may spend the parent's energy (the paper's
        `revise`)."""
    def best(self) -> Optional[TestCase]
```

The pools come from the paper's study. Each one takes a feedback
function, `def(TestCase) -> Float64` (the paper's `Utility`); a test case
is kept if its feedback beats some measure of the pool:

| Pool | Paper | Notes |
|---|---|---|
| `HeapPool(utility, energy=...)` | Heap seed pool | The best in the paper's study: seeds in a max-heap by utility, each mutated until its energy runs out |
| `QueuePool(utility, energy=..., lifo=False)` | FIFO / FILO queues | FuzzChick's default |
| `SingletonPool(utility, energy=...)` | Static / dynamic singleton | Targeted PBT's hill climbing; `energy=-1` never resets |
| `CoveragePool()` | — | The fuzz loop's corpus (`_Corpus`): the simplest test case per feature, picks weighted by feature rarity |

`CoveragePool` is the existing `_Corpus` behind the trait. It needs no
utility function: its feedback is `TestCase.features()`.

### Two runners written with the kit

A QuickCheck-style runner, the paper's Fig. 12:

```mojo
def quick_runner[F: def(mut ConjectureData) raises](
    var test: F, settings: Settings, tests: Int
) raises:
    var s = Session(test^, settings)
    for _ in range(tests):
        if s.generate().failed():
            break
    s.raise_failures("quick_runner")   # shrinks, replays, raises
```

A targeted runner over a heap pool, the paper's Fig. 14. For ETNA's RBT
workload with the typed generator, the utility could be how close a
tree comes to being a red-black tree:

```mojo
def pool_runner[P: SeedPool, F: def(mut ConjectureData) raises](
    var test: F, settings: Settings, var pool: P, seconds: Float64
) raises:
    var s = Session(test^, settings)
    var stop = perf_counter_ns() + Int(seconds * 1e9)
    while perf_counter_ns() < stop and not s.exhausted():
        var parent = pool.sample(s.random)
        var case: TestCase
        if parent:
            case = s.run(s.mutate(parent.value()))
        else:
            case = s.generate()
        if case.failed():
            break
        _ = pool.offer(case, parent)
    s.raise_failures("pool_runner")

def nearly_red_black(case: TestCase) -> Float64:
    return case.score("rbt-validity").or_else(0.0)   # data.target(score, "rbt-validity")

pool_runner(test, settings, HeapPool(nearly_red_black, energy=100), 10.0)
```

## How the existing loops move onto it

- **The fuzz loop** (`_Fuzzer.run`) becomes a `Session` and a
  `CoveragePool`:
  - Its `_mutate` takes a donor instead of the corpus.
  - Its by-key replay moves into `Session.run(Mutation)`.
  - What stays in `_Fuzzer` is the database corpus, the progress lines
    and the time slicing for `fuzz_all`.
- **`run_test` and `given`** keep `ConjectureRunner.run`. Its phases
  depend on one another and on the runner's private state: health
  checks, small examples first, targeting passes interleaved with
  generation, mutations of failures, workers and coverage requirements.
  Rewriting them on the kit would move code without removing any. They
  share the kit's primitives (`generate`, `run`, `shrink`), so a
  runner built with the kit gets the same per-test-case behavior.
- **`Shrinker`** is unchanged. `Session.shrink` moves the runner into a
  `Shrinker` and takes it back, as `shrink_and_replay` does.

## Where directions 3 and 4 fit

- **Combinatorial thinning:** a runner-level policy. Before running a
  generated test case, skip it if its combination of span labels (or of
  `event`s) has been covered N times. It needs `TestCase.features()` and
  a way to generate without running: `session.draft()` → choices, or a
  thinning `SeedPool` that rejects in `offer`. That part is to be
  decided when direction 3 starts.
- **Value-level shrinking:**
  `session.shrink(case, candidates=f)`, where `f(case) -> List[Choices]`
  proposes smaller choice sequences (the paper's external shrinker).
  The integrated shrink runs first, then the candidates are tried
  greedily until none shrinks. It works on choices, so the result can
  still be saved to the database.

## Plan of work

1. Make `ChoiceValue` and `Random` public with their accessors
   (`Status` already is), and add `TestCase`, `Mutation` and `Session` (thin
   wrappers over `ConjectureRunner`). Add tests in
   `tests/test_runners.mojo`: replay, caching, flakiness detection,
   shrink, report and database reuse.
2. Add `SeedPool`, `HeapPool`, `QueuePool` and `SingletonPool`. Put
   `_Corpus` behind `CoveragePool`, and move `_Fuzzer.run` onto the
   kit. The fuzz tests must pass unchanged, and `pixi run fuzz-bench`
   must match its earlier numbers.
3. Add ETNA strategies on the kit: `quick` (the QuickCheck loop),
   `heap`, `queue` and `singleton` over the typed generators, with
   simple utilities. Compare them with `typed-fuzz` in `docs/etna.md`:
   the paper's pool study on our workloads.
4. Document the kit in the book: a how-to ("Write your own runner") and
   a reference page.

## Open questions

1. **Names.**
   - `Session` vs `Runner` (`ConjectureRunner` already exists,
     internally), and `TestCase` vs `Case`.
   - `proptest/runners.mojo` as the module name.
2. **How much of the engine to expose.** The draft exposes choice
   sequences (`Choices`, `ChoiceValue`) so that directions 3 and 4 can
   be built on the kit. The cost is a public type that has to stay
   stable. The alternative keeps `Choices` opaque: no editing, only
   `mutate`, `shrink` and replay.
3. **Pools and the fuzz loop.** `CoveragePool` doesn't use energy; it
   picks parents by feature rarity on every sample. Should step 3 also
   try the paper's energy schedules (1, 10, 100, 1000) on the coverage
   pool, or keep it as it is?
4. **Parallel runners.** The paper's QuickerCheck-style runner runs
   trials in processes. `Settings.workers` does that for `given`
   already. The kit could expose `session.fork(n)` later. Leave it out
   of the first version?
