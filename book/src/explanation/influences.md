# Influences and differences

proptest started as a port of Hypothesis, and its engine still is one,
with shrink passes from Hegel. Its API also borrows from other
property-testing libraries, especially where their designs suit a
statically typed language better than Hypothesis's dynamic one; its
runners from research on property-based testing; and its fuzz loop from
coverage-guided fuzzers. This page says what came from where.

## Hypothesis

From Hypothesis, proptest has:

- **the Conjecture engine**: choice sequences, spans, the shrinker and
  its passes, the data tree, mutation, targeting, the Pareto front, and the
  explain phase;
- **the strategies**: numbers, text, collections, `one_of`, `map`,
  `filter`, `flatmap`, `composite`, `recursive`, `shared`, `functions`,
  `from_regex` with Unicode categories, and `from_type`;
- **the example database**, health checks, deadlines, settings, phases,
  verbosity, `@reproduce_failure` (as `Settings(reproduce=...)`), and
  run statistics;
- **rule-based state machines**, with bundles, preconditions, invariants,
  initialize rules, and swarm testing.

The [differences document](https://github.com/bpr/proptest/blob/master/docs/differences-from-hypothesis.md)
lists every difference from Hypothesis and why. The main ones are
described in [Why the API looks the way it does](mojo-api.md). Not ported:
alternative backends, observability output, the NumPy strategies, the
date, time, email, and IP address strategies, and Hypothesis's tooling
(the pytest plugin, the ghostwriter).

## Hegel

[Hegel](https://github.com/hegeldev/hegel) is a Rust reimplementation of
Conjecture by Hypothesis's developers (`libhegel`). proptest follows it
as a second upstream, and has from it:

- **Shrink passes**: `delete_spans`, `try_shortening_via_increment`,
  `lower_and_bump`, `mutate_and_shrink`, and retrying stalled groups of
  duplicate choices in subgroups;
- **an integer shrinker** that also tries dividing by small and prime
  factors;
- **`Settings.max_test_case_size`**, a test case size limit that a test
  can raise or remove (Hypothesis's is a constant);
- **stateful bundles that hold values by id**, and an **`assume` in a
  rule that rejects only that step**.

## Rust's quickcheck

- **`check(prop)`**: strategies inferred from the property's parameter
  types, like quickcheck's `quickcheck(prop)` and its `Testable` trait.
- **`Outcome`**: a property can pass, fail with a message, or discard its
  input (quickcheck's `TestResult`).

## Haskell's QuickCheck

- **Constraint types**: `Positive[T]`, `NonNegative[T]`, `NonZero[T]`,
  `NonEmpty[T]`, `Sorted[T]`, and `Blind[T]`, from QuickCheck's modifiers.
- **Coverage**: `cover`, `tabulate`, and `check_coverage` with its
  statistical test (`checkCoverage`).
- **`expect_failure`** (`expectFailure`), and **`run_property`**
  (`quickCheckResult`).
- **`PolyA`, `PolyB`, `PolyC`**, the stand-in types for generic code
  (`Test.QuickCheck.Poly`).
- **Generated functions** that print as tables (`Fun`), alongside
  Hypothesis's `functions`.
- **`with_shrinker`**, a shrink function of your own (`shrink`, and
  Hedgehog's `Gen.shrink`), run after the integrated shrinker.

## Rust's proptest

- **Typed state machines**, whose steps are values of a `Transition` type
  (proptest-state-machine).
- **`filter_map`**, **`filter(reason=)`**, **`subsequence`**, **`Index`**,
  **`lazy_just`**, and weighted **`one_of`**.
- **`Settings(fork=True)`**, which runs each test case in a child
  process, so a crash is reported and shrunk like any other failure.

## RapidCheck, and Erlang QuickCheck

- **Model-based testing** with `Command` structs, the model kept separate
  from the system under test (`rc::state`, which follows Erlang
  QuickCheck's `eqc_statem`).
- **`build[T](field["x"](s))`** (`gen::build`), **`apply`**
  (`gen::apply`), weighted **`sampled_from`** (`gen::weightedElement`),
  and **`before_minimal_test_case`** (`rc::beforeMinimalTestCase`).

## PropEr

- **`measure`**, which summarizes a number recorded in each test case in
  the run's statistics.

## QuickerCheck

- **`Settings(workers=k)`**, which generates test cases in `k` forked
  processes, after QuickerCheck's parallel QuickCheck.

## Ephyra

- **Named failures**: `data.signature(name)` (Ephyra's `signature()`),
  which tells failures apart by a name the test gives them.
- **`check_shrinker`**, which tests a `with_shrinker` function.
- The [guide for coding agents](../how-to/agents.md), after Ephyra's
  `STARTUP.md`.

An audit of proptest against Ephyra's regression classes and its replay
contract found seven bugs, which are fixed; each is kept in the
repository's `regressions/` directory, put back in on purpose, to check
that the tests catch it.

## Research on property-based testing

- **The runner kit** (`Session`, `TestCase`, `Mutation`, and the seed
  pools): see [Write your own runner](../how-to/runners.md). It follows
  "Programmable Property-Based Testing" (Keles et al., ICFP 2026).
- **`thinned`**, which runs the test only on the most novel of several
  inputs: QuickCover's generator thinning ("Do Judge a Test by its
  Cover", Goldstein et al., ESOP 2021). See [Test expensive code with
  fewer inputs](../how-to/thinning.md).
- **The benchmarks** in the repository's `tools/etna/`: the binary search
  tree, red-black tree and lambda calculus workloads of ETNA ("Etna: An
  Evaluation Platform for Property-Based Testing", Shi et al., ICFP
  2023), used to compare strategies, runners and shrinkers.

## Fuzzers

- **The fuzz loop's mutator**: Zest's havoc mutations (JQF), and AFL++'s
  and libFuzzer's.
- **Replaying mutations by execution index**, after JQF's Zest.
- **Dictionaries** (AFL++'s and libFuzzer's), and **`traced` values**,
  which record comparisons (AFL++'s CmpLog, libFuzzer's value profile).
- **`CoveragePool`**, the fuzz loop's corpus, after HypoFuzz's.

## What wasn't borrowed

Some ideas from these libraries don't fit Conjecture:

- **Shrinking values directly by default** (QuickCheck's `shrink`, Rust
  proptest's `ValueTree`): Conjecture shrinks the choice sequence instead,
  which needs no per-type code and keeps every invariant. `with_shrinker`
  adds a value-level shrinker to one strategy, when you want one.
- **A size parameter** (QuickCheck's `sized`, RapidCheck's `resize`):
  Conjecture controls sizes through average sizes and a choice budget, and
  a global size would interfere with replay and the database.
- **Macros and derive attributes**: Mojo has no user macros. `check`,
  `from_type`, `composite`, and `TestSuite` discovery cover the same
  ground.

The repository's [ideas document](https://github.com/bpr/proptest/blob/master/docs/ideas.md)
records each idea considered, with the reasons for adopting or rejecting
it.
