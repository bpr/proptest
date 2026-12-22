# A runner kit over choice sequences

Status: done (2026-12-10): `Session`, `TestCase` and `Mutation` in
`proptest/runners.mojo`, the seed pools in `proptest/pools.mojo`, the
fuzz loop moved onto them (tests in `tests/test_runners.mojo`), ETNA
strategies written with the kit (`tools/etna/etna.mojo`, results in
`docs/etna.md`), and the book's pages (`book/src/how-to/runners.md`,
`book/src/reference/runners.md`).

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
| `shrinker` | `session.shrink(failure)`: the integrated shrinker |
| `print` | `session.report()` / `session.raise_failures()` |
| `SeedPool` (`mkPool`, `invest`, `revise`, `sample`, `best`) | the `SeedPool` trait, with heap, FIFO and singleton pools, and the fuzz loop's corpus |

What stays out of this design is a typed property object. A typed
`Property[Args]` would put a type parameter on every runner, and with
it a copy of the engine per test, which AGENTS.md rules out (the engine
compiles once per file because the test function is type-erased). The
kit keeps that rule. The engine inside a `Session` holds the test as a
type-erased `TestFunction`. `Session[F]` is generic over the test's type
only to own the test, so that what the test captures by reference stays
alive as long as the session (as `FuzzTarget` does). Its methods are
thin wrappers over functions that take the `ConjectureRunner`
(`generate_case`, `run_mutation`, `mutate_case`, ...), which the fuzz
loop calls too: it owns its runner without a `Session`.

## The API

`proptest/runners.mojo`, re-exported from `proptest`, has the
reference (its docstrings). In short:

- `Session(test, settings)` for a test that draws its own data (as with
  `given_data`); the name in reports and the default database key are
  the call site.
- Running: `generate()` (afresh, after a novel prefix), `simplest()`,
  `run(choices, extend=0)`, `run(mutation)`.
- Candidates: `mutate(parent, donor=None) -> Mutation`, the fuzz loop's
  mutator. A `Mutation` that changed only values (`by_key`) runs by
  execution index.
- Failures: `shrink(failure, max_calls=-1)`, `failures()`, `report()`
  (shrink, replay with notes, return a `RunReport`, as `run_test`
  does), `raise_failures()` (as `given` does), `reuse()` (replay the
  database's failures now; a session does it by itself before the first
  test case it runs, or the first report).
- State: `name()`, `seed()`, `calls()`, `valid()`, `invalid()`,
  `exhausted()`, and `random`, a random source for the loop's own
  decisions, separate from generation's.
- `TestCase`: `status()`, `failed()`, `origin()`, `error()`, `choices()`,
  `size()`, `simpler_than(other)`, `features()`, `score(label)`,
  `events()`; it prints its status and choices.
- `Choices = List[ChoiceValue]`. `ChoiceValue` and `Random` are now
  public.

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

`proptest/pools.mojo`, re-exported from `proptest`:

```mojo
trait SeedPool(Deinitable, Movable, Sized):
    def sample(mut self, mut random: Random) -> Optional[TestCase]
        """A parent to mutate, or None to generate a test case afresh."""
    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool
        """Consider a test case that has run (mutated from `parent`, or
        generated afresh if None). Returns whether it was kept. A pool
        that doesn't keep it may spend the parent's energy."""
    def best(self) -> Optional[TestCase]
```

`offer` folds the paper's `useful`, `invest` and `revise` into one call.
The pools come from the paper's study (its Rocq library,
`etna-rocq-lib/seedpool`). Each takes a utility function,
`def(TestCase) -> Float64`, and keeps a valid test case whose utility
beats the best in the pool (the library's `HillClimbingUtility`). A
kept test case gets `energy`: the number of mutations of it in a row
that may go unkept before the pool gives up on it.

| Pool | Paper | Behavior |
|---|---|---|
| `HeapPool(utility, energy=100)` | Heap seed pool | Mutates the best until its energy runs out, then drops it; the best pool in the paper's study |
| `QueuePool(utility, energy=100)` | FIFO queue (FuzzChick's default) | Mutates the oldest, which then goes to the back; drops it when its energy runs out |
| `QueuePool(utility, energy=..., lifo=True)` | FILO queue | Mutates the newest until its energy runs out |
| `SingletonPool(utility)` | Static singleton | Hill climbing (Targeted PBT): one test case, mutated for ever, replaced by any better one |
| `SingletonPool(utility, energy=n)` | Dynamic monotonic singleton | Generates afresh once the energy runs out, until a better test case comes |
| `SingletonPool(utility, energy=n, resetting=True)` | Dynamic resetting singleton | Drops the test case once the energy runs out, and starts over |
| `CoveragePool()` | — | The fuzz loop's corpus (formerly `_Corpus`): the simplest test case per feature; picks by feature rarity, and generates afresh one time in ten |
| `CoveragePool(energy=n)` | Energy schedules | Mutates each entry it picks `n` times in a row (`fuzz(energy=n)`) |

The heap, queue and singleton pools generate afresh only while they
have nothing to mutate. An invalid test case is never kept, and spends
its parent's energy. The differences from the Rocq library are listed
in `docs/differences-from-hypothesis.md` §3.12.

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
    s.raise_failures()   # shrinks, replays, raises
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
        var tc: TestCase
        if parent:
            tc = s.run(s.mutate(parent.value()))
        else:
            tc = s.generate()
        if tc.failed():
            break
        _ = pool.offer(tc, parent)
    s.raise_failures()

def nearly_red_black(tc: TestCase) -> Float64:
    return tc.score("rbt-validity").or_else(0.0)   # data.target(score, "rbt-validity")

pool_runner(test, settings, HeapPool(nearly_red_black, energy=100), 10.0)
```

## How the existing loops move onto it

- **The fuzz loop** (`_Fuzzer.run`), done in step 2, runs on the kit's
  steps with a `CoveragePool`:
  - It calls `generate_case`, `mutate_case` (with the whole corpus as
    donors) and `run_mutation` on its runner, and `sample` and `offer`
    on its pool.
  - The by-key replay is `run_mutation`'s; the parent's execution-index
    keys are cached on its result (`ConjectureResult.exec_keys`), as
    the corpus entries cached them before.
  - What stays in `_Fuzzer` is the database corpus, the progress lines
    and the time slicing for `fuzz_all`.
  - `pixi run fuzz-bench guided all 1 30` gives the same counts for
    every seed as before, in 2 min 5 s against 2 min 1 s (about 3%
    longer; without the key cache it was 9% longer).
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

- **Combinatorial thinning:** decided 2026-12-11 as a strategy,
  `thinned(s, candidates, strength)`, not a runner-level policy, so that
  every runner gets it; built (see `docs/thinning.md`). A kit runner
  that only calls `generate()` thins every test case.
- **Value-level shrinking:** built 2026-12-12 as a strategy too,
  `with_shrinker(s, f)` with `f(value) -> List[value]`, rather than a
  `session.shrink(failure, candidates=...)` hook over choices: a value
  shrinker can't name the choices that make a value, and a strategy
  reaches every runner. `Session.shrink` and `report` run it after the
  integrated shrink; see `docs/value-shrinking.md`.

## Plan of work

1. *Done 2026-12-09.* `ChoiceValue` and `Random` made public, and
   `TestCase`, `Mutation` and `Session` added. The fuzz loop's mutator
   and features moved to `internal/mutate.mojo`; the mutator takes its
   donors through a closure, picked from the same random stream as
   before, so the fuzz loop behaves the same. Tests cover generation,
   replay and caching, the error of a cached failure, shrinking (with
   a call limit), reports, mutations (including by-key replay), flaky
   tests, exhaustion, database reuse, and the lifetime of what a test
   captures.
2. *Done 2026-12-09.* `SeedPool`, `HeapPool`, `QueuePool` and
   `SingletonPool` added, after the paper's Rocq library. `_Corpus` is
   now `CoveragePool`, and `_Fuzzer.run` runs on the kit's steps. The
   fuzz tests pass unchanged, and `fuzz-bench` gives the same counts.
   `TestCase` is now implicitly copyable (it is a shared pointer and a
   string). Tests cover each pool's choices and energy, and a heap-pool
   runner that finds in about 250 test cases a failure that generation
   alone misses in 20_000.
3. *Done 2026-12-09.* ETNA strategies on the kit: `quick` (the
   QuickCheck loop) and the six pools over the typed generators, with
   an energy and a utility (`size` or `features`) in the strategy name,
   and `CoveragePool(energy=n)` (`fuzz(energy=n)`, a `fuzz-bench`
   argument). The kit's runners take about 60 lines in
   `tools/etna/etna.mojo`. Results (`docs/etna.md`):
   - On typed RBT, the pools leave 25 tasks unsolved, against 29 for
     `run_test` and 27 for the fuzz loop. The heap pool at energy 1000
     leaves 21.
   - The coverage pool's energy won on neither benchmark, so its
     default stays 1.
   - Left to try: the heap pool's energy above 1000 (it was still
     improving), and a utility that lets a pool keep a nearly valid
     test case (the pools keep only valid ones, so on typed RBT they
     climb only after a valid tree turns up).
4. *Done 2026-12-10.* The book has a how-to, "Write your own runner"
   (a QuickCheck loop, editing choices, a heap-pool runner, choosing a
   pool, writing a pool), a reference page, "The runner kit", and
   glossary entries for runners and seed pools. Every example runs
   under `pixi run book-test`.

## Decisions

Decided 2026-12-09:

- The names `Session` and `TestCase`, and public, editable choice
  sequences (`Choices`, `ChoiceValue`).
- **Energy on the coverage pool.** `CoveragePool` picks parents by
  feature rarity on every sample and has no energy. Step 3 also tries
  the paper's energy schedules (1, 10, 100, 1000 mutations per pick) on
  it, as an option, and compares them with the current behavior on ETNA
  and `fuzz-bench`. The default changes only if a schedule wins on both.
  None did, so the default stays 1.
- **No parallel runners in the first version.** The paper's
  QuickerCheck-style runner runs trials in processes, and
  `Settings.workers` already does that for `given`. A `session.fork(n)`
  can come later. Running test cases on a GPU (through MAX or Mojo's
  `std.gpu`) doesn't fit the engine: a test case is arbitrary,
  allocating, raising CPU code, and the engine's tree and shrinker are
  pointer-chasing and branchy. The case where a GPU helps is testing a
  GPU kernel, by batching many test cases' inputs into one launch; that
  would be a batched test function in a separate package, not part of
  the kit.
