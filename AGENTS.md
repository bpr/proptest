# AGENTS.md

Project context for AI coding assistants working in this repository.

## Overview

proptest is a property-based testing framework for Mojo 1.3, inspired by
Hypothesis. Its engine is a port of Hypothesis's Conjecture; much of the
typed API comes from Rust's proptest and quickcheck, Haskell's QuickCheck,
and RapidCheck (see `docs/ideas.md`).

- Hypothesis source (reference for porting): `~/src/python/hypothesis/hypothesis/src/hypothesis`
- Hegel source (a second reference: libhegel, a Rust Conjecture by the Hypothesis developers): `~/src/rust/hegel/libhegel/src/native`
- `docs/upstream.md`: how far Hypothesis and Hegel have been reviewed, how to review their updates, and the backlog of ideas to port.
- `README.md`: user-facing API, the proptest <-> Hypothesis file map, and the list of deliberate differences.
- `docs/differences-from-hypothesis.md`: every deviation from Hypothesis and why.

## Tech stack

- Mojo 1.3 (1.3.0, from the stable max channel, pinned exactly as the conda
  recipe pins it), managed with pixi. The source must also build with the Mojo 1.4 nightlies:
  the `mojo14` pixi environment (`pixi run -e mojo14 ...`) has the latest
  one. 1.3 is the floor (use enums, unions, guards and the rest of 1.3
  freely), but nothing that only 1.4 has.
- Stdlib sources: `~/src/mojo/repos/modular/Mojo/stdlib/std`
- Docs/changelog: `~/src/mojo/repos/modular/Mojo/docs` (check these when unsure of an API).
- Optional: NuMojo, used only by `extras/`.
- Modular's official agent skills
  ([modular/skills](https://github.com/modular/skills)) are cloned at
  `~/src/mojo/repos/skills` and linked into `~/.claude/skills/`;
  elsewhere, install them with `npx skills add modular/skills`.
  `mojo-syntax` corrects outdated Mojo: read it before writing Mojo here.
  This repository's own skills, `.claude/skills/mojo-code-style` and
  `.claude/skills/mojo-docstring-style`, apply Modular's stdlib code and
  docstring style guides with this project's exceptions; other agents can
  read their `SKILL.md` files directly.

## Project layout

| Path | Contents |
|---|---|
| `strategies/` | Strategy structs and combinators |
| `strategies/types.mojo` | `from_type`, `Arbitrary`, and extensions giving the standard types strategies |
| `strategies/constraints.mojo` | Constraint types (`Positive`, `NonEmpty`, `Via`, ...) implementing `Arbitrary` |
| `commands.mojo` | Model-based testing: `Command`, `Commands`, `commands()` (after RapidCheck) |
| `runners.mojo` | The runner kit: `Session`, `TestCase`, `Mutation`, and the steps as functions over a `ConjectureRunner` (see `docs/runner-kit.md`) |
| `pools.mojo` | Seed pools for the kit: `SeedPool`, `HeapPool`, `QueuePool`, `SingletonPool`, and `CoveragePool` (the fuzz loop's corpus) |
| `internal/` | Engine internals (e.g. `pareto.mojo`) |
| `internal/charmap_data.mojo`, `internal/decomposition_data.mojo` | **Generated** by `tools/gen_unicode.mojo` (`pixi run gen-unicode`) |
| `tests/` | `test_*.mojo` suites and `run_all.sh`; `test_contracts.mojo` holds the contracts (properties of proptest itself, one per class of bug) |
| `regressions/` | Fixed bugs, put back in on purpose: per bug, `injection.patch` and `meta.json`; `run.py` checks that the contracts catch each one (see `regressions/README.md`) |
| `extras/` | NuMojo integration and its tests |
| `tools/` | The Unicode table generator and the fuzz loop benchmark (`fuzz_bench.mojo`), in Mojo |
| `tools/etna/` | ETNA-style benchmarks: BST, red-black tree and STLC workloads with mutants (see `docs/etna.md`) |
| `docs/` | Design notes, including the differences doc |
| `book/` | The mdbook user guide (`book/src/`); `book/check-examples.sh` runs its complete examples |

## Architecture

### Strategies
- Strategies are structs conforming to `Strategy`, with an associated
  `comptime Value` and `do_draw(self, mut data: ConjectureData)`.
- Always draw through `data.draw(s)` / `draw(data, s)`, which wraps the draw in a
  span labeled `s.label()`. The shrinker relies on spans.
- Combinators are free functions over closure type parameters, e.g.
  `map[S, R, //, F: def(S.Value) raises -> R](var s: S, var f: F)`.
  Trait default methods generic over closures of `Self.Value` hit a compiler bug.
- Combinator structs are `Copyable where` their parts are.
- `BoxedStrategy[T]` type-erases a strategy with a raw heap pointer and thin
  function pointers (draw/clone/free) built from nested non-capturing defs in its
  generic `__init__` (pattern from `std/format/tstring.mojo`). Used by
  `one_of` over a list and by `recursive`; `one_of(s1, ..., s6)` returns the
  unboxed, variadic `Alternatives[*Ss]` (a `Tuple` of strategies,
  dispatched with `comptime for`).

### Reporting `given` arguments
- `given` formats its arguments after the test runs (in a `finally`) and
  inserts them before the test's own notes (`_note_given(..., at=mark)`),
  so that generated functions can print the calls made.
- A `Function` from `functions()` points at its test case's
  `ConjectureData`. `freeze()` and `__deinit__` revoke its liveness token
  (`data.live_tokens`); never move a `ConjectureData` while a test runs.

### Execution indexing
- The fuzz loop replays value-only mutations by key, not position
  (`internal/exec_index.mojo`, after Zest): `ConjectureData.exec_index`
  tracks keys in `start_span` and `_draw`, and `choice_keys`
  (`internal/mutate.mojo`, with the fuzz loop's mutator) computes the same keys from a finished result
  (cached in `ConjectureResult.exec_keys` by `runners.run_mutation`). Keep the two in step
  (`test_replaying_by_key_reproduces_the_test_case` checks it).

### Forked test cases
- With `Settings(fork=True)` (or `timeout=`), `ConjectureRunner.execute`
  runs each test case in a `fork()`ed child (`internal/fork.mojo`). The
  child logs nodes, spans, and final-replay notes to shared memory as it
  goes (hooks in `ConjectureData`), then the rest of the result; the
  parent rebuilds the test case from the log, so a crash is a shrinkable
  failure. Validate anything read from the log: the child may have
  corrupted its memory.
- Without fork, `internal/crash.mojo` installs a handler for fatal
  signals that names the crashing test and the seed to rerun it with in
  fork mode. It keeps its state in the stdlib's private `_Global` (Mojo
  has no globals); `ConjectureRunner.crash_flag` marks when a test case
  is running. The handler must make only async-signal-safe calls.

### Control flow
- `ConjectureData.mark_*` sets `status`, freezes, and raises `Error(STOP_TEST)`.
- `assume` raises `Error(UNSATISFIED_ASSUMPTION)`.
- Any other error is a test failure; its "interesting origin" is the
  `At file:line:col: Kind` prefix (`engine.interesting_origin`), or
  `Signature "name"` for a failure the test named (`data.signature`,
  `fail(msg, signature=)`, `with_signature`; the message then starts
  `Signature "name": `).

### Engine and ownership
- `ConjectureRunner` owns the test closure as a `TestFunction`, which
  erases its type (as `BoxedStrategy` does), so the engine compiles once
  per file, not once per test. Keep the runner, the shrinker and the fuzz
  loop free of type parameters: each one multiplies the engine's code
  by the number of tests.
- `Shrinker` takes the runner by move and returns it with `release()`.
- Results are shared as `Result = ArcPointer[ConjectureResult]`; identity is `result[].id`.
- Mojo has no globals, so per-run state (constants pools, RNG, tree) lives on the
  runner and is passed down.

### Choice representation
- Integer choices are `Int128`.
- Strings/bytes are `List[UInt32]` in `ChoiceValue.seq`.

### Shrinking
- Passes are numbered (`N_PASSES`) and run one position at a time by
  `Shrinker.step` / `greedy_shrink` (Hypothesis's `fixate_shrink_passes`).
- To add a pass, extend `pass_name`, `positions`, and `pass_at`. Passes
  from libhegel (`delete_spans`, `try_shortening_via_increment`,
  `lower_and_bump`, `mutate_and_shrink`) are numbered after Hypothesis's;
  the first round's order (libhegel's) is set in `greedy_shrink`.
  `mutate_and_shrink` is random: its positions are sweeps, and
  `greedy_shrink` ends its turn after a shrink and keeps it out of
  `parallel_step`. A pass whose candidates
  sort above the target (a raised choice that may realize a shorter test
  case) runs them with `run_reshaped`, not `consider`.
- After the passes, `Shrinker.shrink_values` takes value-level steps for
  `with_shrinker` draws (spans labeled `SHRINK_STEPS_LABEL`): a step
  is the choices `True, index` before the span's final `False`. Such a
  target sorts above the integrated result, so `shrink_and_replay`
  reports the shrinker's target when it holds a step
  (`took_value_steps`).
- After shrinking, `Shrinker.explain` varies each top-level draw
  (`ConjectureData.arg_spans`); comments reach the report via
  `ConjectureData.arg_comments` on the final replay.

### Targeting
- Per-label hill climbing in the engine.
- A Pareto front (`internal/pareto.mojo`, only with a database) optimized in
  `core.run_test` with `Shrinker(pareto=True)`, capped at 10 x `max_examples` calls.

### `from_type`
- Standard types (`List`, `Dict`, `Tuple`, scalars, ...) get strategies
  from `__extension` blocks implementing the private `_StandardArbitrary`;
  user types implement `Arbitrary`. Other structs are built by writing
  fields at `reflect[T].field_offset` into uninitialized memory.

## Rules

- Follow Modular's stdlib code and docstring style guides as
  `.claude/skills/mojo-code-style/SKILL.md` and
  `.claude/skills/mojo-docstring-style/SKILL.md` apply them here: they
  hold the current guides and list where this project departs from them.
- **Generated files:** edit the generator in `tools/`, never
  `internal/charmap_data.mojo` or `internal/decomposition_data.mojo`
  directly, then regenerate.
- **Deviations from Hypothesis:** record each one, with the reason, in
  `docs/differences-from-hypothesis.md` when porting more, including
  ideas taken from Hegel. When an item from `docs/upstream.md` is ported,
  mark it done there.
- **Fixed bugs:** each one gets an entry in `regressions/` (the fix
  reversed, plus the contract in `tests/test_contracts.mojo` that
  catches its class), checked with `pixi run regressions <id>`. The steps
  are in `regressions/README.md`.

## Testing

- Each test file ends with `TestSuite.discover_tests[__functions_in_module()]().run()`.
- `tests/run_all.sh` sets `PROPTEST_DATABASE=none` and runs the files in
  parallel, `PROPTEST_JOBS` at a time (default 2), each in a systemd scope
  capped at `PROPTEST_MEM_MAX` (default 8G) when `systemd-run --user` works.
- Compiling a test file takes 30 s to 2 minutes and 1.0 to 1.5 GB (measured
  2026-12-06 with an empty compile cache); tests run in seconds. Raise
  `PROPTEST_JOBS` only if `PROPTEST_JOBS` x `PROPTEST_MEM_MAX` fits in free
  memory. Memory grows with the generic instantiations in a file. Before the
  engine erased the test function's type (`TestFunction`), each test
  compiled its own copy of the runner and the shrinker, and files took up
  to 7.6 GB; `test_strategies.mojo` took 14 GB before it was split.
- Mojo caches compiled code by content in
  `.pixi/envs/default/share/max/cache/.mojo_cache`, so a file that hasn't
  changed recompiles in seconds. To measure compile time or memory, point
  `MODULAR_HOME` at a directory holding a copy of
  `.pixi/envs/default/share/max/modular.cfg`, with its `cache/` emptied.
- `TestSuite` prints its per-test timings in milliseconds, without a
  unit (`pass [ 13.712 ]` is 13.7 ms). Use `time` on a built binary when
  measuring performance.

## Mojo 1.3 gotchas

- Closure capture lists go after `raises`, or after the arguments if it
  doesn't raise: `def f(x: Int) raises {mut self} -> Bool:`,
  `def g(k: Int) {xs} -> Int:`.
- A closure kept past the function that builds it (in a `TestFunction`,
  say) must capture by value (`{var x}`; `{var f^}` moves a closure in):
  a default capture is a reference, and the type erasure hides the
  dangling. For the same reason, whatever owns such a closure must carry
  its type (`FuzzTarget[P]`, `Session[F]`), or the variables the test
  captures by reference are destroyed after their last visible use.
- `case` is a keyword (`match`); don't name a variable `case`.
- No negative list indexing.
- No `len(String)`.
- An error raised inside `with TemporaryDirectory() as d:` is
  swallowed (`mojo-bugs/unfiled/tempdir-exit-swallows-errors`): keep
  assertions and anything else that may raise out of the block.
- `Float64.max` is infinity; use `max_finite`. (`MAX`, `MIN`, `MAX_FINITE` and
  `MIN_FINITE` are the deprecated names.)

## The book

- `book/src/` follows Hypothesis's documentation: tutorial, how-to,
  explanation, reference. Keep it in step with API changes.
- Every ```` ```mojo ```` block must be a complete program, which
  `pixi run book-test` compiles and runs. Hide the imports and `main` that
  a short snippet needs with a leading `~` (mdbook's hidden lines, set in
  `book/book.toml`). Signatures in the reference go in
  ```` ```mojo-sig ```` blocks; the check imports the names they declare.
  Show real output in ```` ```text ```` blocks, taken from running the
  example.
- `.github/workflows/book.yml` builds the book with mdbook and publishes it
  to GitHub Pages (https://bpr.github.io/proptest/) on pushes to `master`
  that touch `book/`. It doesn't run `book-test`, which needs Mojo.
