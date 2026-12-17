# Regressions: fixed bugs, put back in on purpose

Each bug fixed in proptest gets an entry here. The entry holds the fix,
reversed, as a patch, and names the tests that catch the bug. Two kinds of
test catch it:

- **Oracles** are contracts: properties of proptest itself, in
  [`tests/test_contracts.mojo`](../tests/test_contracts.mojo), each
  covering a whole class of bugs. An oracle that passes with the bug put
  back is too weak for its class.
- **Regression tests** are the narrow tests written with the fix, which pin
  the case that was found.

The method, the layout and most of the runner follow the regressions
catalog of [Ephyra](https://github.com/datadog-labs/ephyra), the Rust
property-based testing library (`regressions/` there). That catalog
adapts the layout of
[etna-workloads](https://github.com/datadog-labs/etna-workloads) to a code
base that changes every day.

```sh
pixi run regressions                # every entry: the clean tree passes, each injection is caught
pixi run regressions ID ...         # only some entries
pixi run regressions --matrix       # every entry's tests against every injection
pixi run regressions --check        # only check that every injection applies and reverses
```

The runner copies `proptest/` and `tests/` to a scratch directory: one
copy for the clean tree, and one per entry with its injection applied.
Your working tree is never touched, and uncommitted changes are tested as
they are. It builds each test file it needs with `mojo build` and runs
the named tests with `TestSuite`'s `--only`. Builds run `PROPTEST_JOBS`
at a time (default 2), each in a systemd scope capped at
`PROPTEST_MEM_MAX` (default 8G), as `tests/run_all.sh` does; `--jobs` and
`--mem-max` override both. A build takes 1.0 to 1.5 GB and 30 s to 2
minutes, because an injection changes the library and so every file that
imports it is rebuilt. `--keep` keeps the scratch copies and the log
(`log.txt`), which has every build's and every run's output.

## What it checks

- **The injection is exact.** `injection.patch` applies to the current
  tree, changes something, and reverses back to it byte for byte. It
  touches only `proptest/`, never the tests.
- **Fix soundness.** On the clean tree, every oracle and regression test
  passes.
- **Bug soundness.** With the injection applied, each of the entry's
  oracles and regression tests fails. A test also counts as failing when
  its binary dies, or runs longer than `--timeout` (600 s by default).
  Non-termination is a class of bug too.

The contracts run proptest under proptest with fixed seeds, so a contract
fails the same way every time.

## The entries

| entry | bug | class | fixed in |
|---|---|---|---|
| [`floats32-rounds-outside-its-bounds`](floats32-rounds-outside-its-bounds) | `floats32()` draws values outside bounds that aren't `Float32` values | generator-domain | 5b19099 |
| [`floats32-accepts-a-range-without-float32-values`](floats32-accepts-a-range-without-float32-values) | `floats32()` accepts bounds with no `Float32` between them | generator-domain | 5b19099 |
| [`floats-without-subnormals-returns-a-subnormal-bound`](floats-without-subnormals-returns-a-subnormal-bound) | `floats(lo, hi, allow_subnormal=False)` draws a subnormal bound | generator-domain | 3082187 |
| [`shrink-function-error-is-a-test-failure`](shrink-function-error-is-a-test-failure) | a `with_shrinker` function's error replaces the test's failure, or is a second one | report-failure-kept | 5b19099 |
| [`session-of-rejections-passes`](session-of-rejections-passes) | `Session.raise_failures()` passes when every test case was rejected | verdict-evidence | 5b19099 |
| [`fuzz-of-rejections-passes`](fuzz-of-rejections-passes) | `FuzzTarget.fuzz()` passes when every test case was rejected | verdict-evidence | 5b19099 |
| [`fuzz-all-of-rejections-passes`](fuzz-all-of-rejections-passes) | `fuzz_all()` passes a target whose every test case was rejected | verdict-evidence | 5b19099 |
| [`coverage-run-says-it-stopped-at-max-examples`](coverage-run-says-it-stopped-at-max-examples) | a run that `check_coverage` kept going says it stopped at `max_examples` | report-exit-reason | 3c1594a |
| [`session-forgets-saved-failures`](session-forgets-saved-failures) | a `Session` replays saved failures only if the loop calls `reuse()` | replay | eb78257 |

These contracts (in `tests/test_contracts.mojo`) catch them:

- `test_a_ranged_strategy_draws_inside_its_range_or_refuses_an_empty_one`
  (generator-domain): `floats`, `floats32`, `integers` and `lists` sizes,
  over bounds drawn near `Float32` values, a few `Float64` steps off,
  often close together. Each draws only values inside its bounds, and
  raises `InvalidArgument` exactly when they hold no value. Whether a
  range holds a `Float32` is worked out with the stdlib's `nextafter`,
  apart from `floats32`'s own rounding. `floats` also gets bounds near
  the subnormals, with and without `allow_subnormal`; without it, a draw
  must not be subnormal, and a range holding only subnormals must raise.
- `test_a_runs_verdict_matches_what_its_test_cases_did`
  (verdict-evidence): a run in which every test case was rejected (by
  `assume`, a filter or `mark_invalid`) raises; one in which a quarter
  were rejected passes. This holds for every driver: `given_data`, a
  `Session`, `FuzzTarget.fuzz` and `fuzz_all`.
- `test_a_report_shows_the_tests_own_failure` (report-failure-kept): a
  test with one way to fail reports one failure, with its own error,
  whatever its `with_shrinker` function does (shrink, find nothing, or
  raise on some values or all of them).
- `test_a_runs_exit_reason_says_why_it_stopped` (report-exit-reason): a
  run says it stopped at `max_examples` only when it ran exactly that
  many valid test cases. A run that `check_coverage` kept going past
  them says so.
- `test_a_saved_failure_is_replayed_by_the_next_run_of_its_test`
  (replay, after Ephyra's `replay_contract.rs`): a failure one run found
  and saved, the next run of the same test replays, with another seed,
  whatever drives either run (`given_data`, a `Session`,
  `FuzzTarget.fuzz`, `fuzz_all`). The test then fails only on the saved
  value, so only a replay finds it. A run under another key replays
  nothing, and once the test passes on it, the saved failure is
  deleted.

## An entry

`regressions/<id>/` holds:

- `injection.patch`: the fix, reversed. Applying it puts the bug back. It
  is a unified diff from the repository root (`a/proptest/...`) and
  touches only `proptest/`.
- `meta.json`, with these fields:

| field | meaning |
|---|---|
| `id` | the directory's name: what goes wrong, in a few words |
| `title` | one line, as an issue title |
| `class` | the contract the bug breaks, shared by its siblings: `generator-domain`, `verdict-evidence`, `report-failure-kept`, `report-exit-reason`, `replay`, ... (Ephyra's names where one fits) |
| `symptom` | `wrong-result`, `soundness-false-pass`, `false-failure`, `crash`, `non-termination`, `data-loss`, ... |
| `cause` | the root cause, in a sentence |
| `found_by` | how the bug was found |
| `fixed_in` | the commit that fixed it, or `never shipped` for a bug written only to test a contract |
| `oracles` | the contracts that must fail with the injection: `{"file": "tests/test_contracts.mojo", "name": "test_..."}` |
| `regression` | the narrow tests that pin the case found (`file` and `name`), which must also fail with the injection |

## Adding a bug

1. Find the contract for the bug's class in `tests/test_contracts.mojo`,
   or write one, against the buggy code. See it fail. A contract draws
   the inputs of the class (bounds, settings, drivers, helper functions)
   and checks what proptest promises for all of them. It doesn't check
   only the case that was found.
2. Fix the bug. The contract passes. If it fails for another reason,
   that's another bug of the class: fix it too, with its own entry.
3. Write the narrow regression test for the case that was found.
4. Make the entry. `injection.patch` is the fix reversed, restricted to
   `proptest/`. For a fix commit `F`, start from
   `git diff F F^ -- proptest`, and keep only the hunks of this bug.
   Then write `meta.json`, and add a row to the table above.
5. Run `pixi run regressions <id>`, and `--matrix` to see which other
   contracts catch it.

## When a patch stops applying

The library changes and the patches don't. `pixi run regressions --check`
lists the ones that no longer apply. Re-derive such an entry on the
current tree: write the change that puts the bug back, by hand if the
code moved, then check it again. Don't delete an entry because its patch
went stale. The bug it records can come back.
