# Tests and results

Everything here is imported from `proptest`. Functions that run tests take
an optional `location` keyword argument, which defaults to the caller's
source location. It names the test in reports and keys it in the example
database; you only need it when wrapping these functions in your own
helpers.

## Running tests

### `given`

```mojo-sig
given(s1, test, settings=Settings())
given(s1, s2, test, settings=Settings())
...                                        # up to six strategies
```

Runs `test(a1, ..., aN)` on values drawn from the strategies, `max_examples`
times (see [How many times will proptest run my test?](../explanation/test-case-count.md)).
If the test raises, shrinks the failing input and raises an `Error` whose
message is the failure report. The test's parameter types must be the
strategies' value types. It formats the arguments after the test runs, so
generated `Function`s can print the calls made.

### `check`

```mojo-sig
check(prop, settings=Settings())
```

Like `given`, with each argument drawn by `from_type` from the property's
parameter types. `prop` takes one to six arguments and either raises on
failure, returns `Bool` (`False` fails with `check: the property returned
False`), or returns an `Outcome`.

### `given_data`

```mojo-sig
given_data(test, settings=Settings())   # test: def(mut ConjectureData) raises
```

Runs a test that draws its own values with `data.draw(strategy, label)`
(Hypothesis's `st.data()`). Reports list each draw as `Draw n (label):
value`.

### `check_examples`

```mojo-sig
check_examples(examples: List[V], test)
```

Runs `test` on each explicit example (Hypothesis's `@example`), raising
`Falsifying explicit example` for the first that fails. Explicit examples
are not shrunk.

### `run_test`

```mojo-sig
run_test(test_fn, settings, name) -> RunReport   # test_fn: def(mut ConjectureData) raises
```

The engine entry point used by the functions above: generate, shrink, and
replay, then return a `RunReport` without raising for failures. `name`
identifies the test in reports, and its `settings.database_key` should be
set if you use the database.

### `fuzz_target`

```mojo-sig
fuzz_target(s1, test, settings=Settings()) raises -> FuzzTarget[...]
fuzz_target(s1, s2, test, settings=Settings()) raises -> FuzzTarget[...]
...                                        # up to six strategies
fuzz_target_data(test, settings=Settings()) raises -> FuzzTarget[...]
```

Makes a fuzz target from the same arguments as `given` (or
`given_data`), without running it. `target.fuzz_one_input(bytes)` runs
the test once, reading its choices from `bytes` (Hypothesis's
`fuzz_one_input`). It returns the canonical bytes that replay the test
case if the test passed, `None` if the bytes don't make a valid test case,
and raises the test's error if it failed, after saving the example to the
database. The target owns the test and its strategies.

```mojo-sig
target.fuzz(seconds=60, *, max_inputs=None, guided=True, energy=1) -> FuzzReport
```

Fuzzes the test for `seconds` (or `max_inputs` test cases), keeping a
corpus of test cases that covered something new and mutating them. It
raises the shrunk failures, as `given` does, if it finds any, and returns
a `FuzzReport` (`inputs`, `valid`, `corpus`, `features`, `max_count`, `seconds`)
otherwise. The corpus stays with the target, so calling `fuzz` again
continues where it stopped (the report counts only the call's own test
cases and time; `target.totals()` gives the totals so far). With a database, the corpus is saved under
`<database_key>.fuzz`. With `guided=False`, every test case is generated
afresh (a baseline for measuring the guidance). With `energy=n`, each
corpus entry picked is mutated `n` times in a row before the next pick
(`CoveragePool(energy=n)`). See [Drive a test from a fuzzer](../how-to/fuzzing.md).

### `fuzz_all`

```mojo-sig
fuzz_all(*targets, seconds=60, max_inputs=None, verbose=False) -> List[FuzzReport]
```

Fuzzes several targets for `seconds` between them (or `max_inputs` test
cases in all), giving each 0.1 s slice (or 250 test cases; 50 for a
target's first) to the target expected to cover new features fastest:
one over the test cases since it last did, divided by its time per test
case (not counting time spent waiting for a CPU, on Linux), as in
HypoFuzz. One slice in ten goes to a target at random. A
target that fails or runs out of test cases gets no more slices; its
failure is shrunk at once, announced in one line (unless its verbosity is
quiet), and raised with any others when the time is up. Returns a
`FuzzReport` per target, in order. See
[Fuzz many tests at once](../how-to/fuzzing.md#fuzz-many-tests-at-once).

## Inside a test

### `assume`

```mojo-sig
assume(condition: Bool) raises
```

Discards the current test case if `condition` is false. Discarded test cases
don't count towards `max_examples`; too many fail the `filter_too_much`
health check.

### `fail`

```mojo-sig
fail(msg: String, *, signature: String = "") raises
```

Fails the test with `msg`. Like the `std.testing` assertions, the error
records where it was raised, which is how proptest tells distinct bugs
apart. With a `signature`, the failure is named instead: failures with
the same name are the same bug wherever they were raised, and the report
starts the error with `Signature "name": `.

### `with_signature`

```mojo-sig
with_signature(name: String, error: Error) -> Error
```

`error`, named `name`, to re-raise from a test: `except e: raise
with_signature("parse error", e)`. Named failures are told apart by name,
not by where they were raised. See [Tell bugs
apart](../how-to/debugging.md#tell-bugs-apart).

### `ConjectureData` methods for tests

In `given_data` tests, `composite` functions, state machine rules, and
`Arbitrary.arbitrary`:

| Method | Description |
|---|---|
| `data.draw(strategy, label="")` | Draw a value. With a label, the value is named in reports. |
| `data.note(msg)` | Add a line to the report of the final, shrunk example. |
| `data.event(label)` | Record an event, counted in the run's statistics. |
| `data.signature(name)` | Name the failure that follows, if any: failures are told apart by name, not by where they were raised. An error with its own name (`fail(msg, signature=)`, `with_signature`) keeps it. |
| `data.feature(x: UInt64)` | Record a coverage feature for `FuzzTarget.fuzz`: a test case with a new one joins the corpus. Ignored outside fuzzing. |
| `data.count(site: UInt64, n: Int = 1)` | Add `n` to the count at `site`; `FuzzTarget.fuzz` keeps the test case with the highest count at each site (PerfFuzz), to find slow inputs. Ignored outside fuzzing. |
| `data.tabulate(table, value)` | Record a value in a statistics table. |
| `data.measure(name, x: Float64)` | Record a number; the statistics give the minimum, median, mean, 90th percentile and maximum for each name. |
| `data.cover(percent, condition, label)` | Declare a coverage requirement. |
| `data.target(score, label="")` | Report a score for targeted search to maximize. |

The low-level methods, for making primitive choices, are in
[Writing strategies: the low-level API](internals.md).

## Exploring strategies

### `example`

```mojo-sig
example(strategy, seed: Optional[UInt64] = None) -> S.Value
```

One random value from `strategy`, for exploring interactively; not for use
in tests.

### `find`

```mojo-sig
find(strategy, condition, settings=Settings(max_examples=2000, database=None)) -> S.Value
```

The simplest value satisfying `condition` (`def(S.Value) raises -> Bool`),
found by searching and then shrinking. Raises `NoSuchExample` if none is
found.

### `check_shrinker`

```mojo-sig
check_shrinker(strategy, shrink, valid, settings=Settings(), *, candidates: Int = 64, max_steps: Int = 1000)
```

Tests `shrink`, a shrink function for `with_shrinker(strategy, shrink)`
(values must be `Copyable` and `Equatable`). For values from `strategy`
it checks that `valid` (`def(S.Value) raises -> Bool`) accepts the value
and each of the first `candidates` candidates; that no candidate equals
its input; and that taking the first candidate again and again ends
within `max_steps` steps, without a cycle, through values `valid`
accepts. Raises as `given` does, with the simplest value that breaks a
rule, at the call, with the rule as the error's kind: `InvalidValue`,
`InvalidCandidate`, `CandidateEqualsInput`, `ShrinkCycle` or
`ShrinkNeverEnds`. See [Shrink with a function of your
own](../how-to/shrinking.md#check-the-shrink-function).

## Results

### `Outcome`

A result type for properties passed to `check` (quickcheck's
`TestResult`):

| Constructor | Meaning |
|---|---|
| `Outcome.passed()` | The property held. |
| `Outcome.discard()` | The input doesn't count, like `assume(False)`. |
| `Outcome.fail(message)` | The property failed; `message` goes in the report. |
| `Outcome.of(condition, message="")` | `passed()` if `condition`, else `fail(message)`. |

`is_failure()` says whether it's a failure. `Outcome` implements the
`Testable` trait (`check_result(self) raises`), which `check` accepts as a
property's return type.

### `run_property`

```mojo-sig
run_property(strategy, test, settings=Settings()) -> PropertyResult[S.Value]
```

Runs `given(strategy, test)` and returns what happened instead of raising
(QuickCheck's `quickCheckResult`). Use `tuples(...)` for several arguments.

### `PropertyResult[T]`

| Member | Description |
|---|---|
| `passed()` | Whether the property held. |
| `counterexample: Optional[T]` | The shrunk failing value (of the first failure). |
| `message: String` | The report `given` would have raised (empty if it passed). |
| `blob: String` | A string for `Settings(reproduce=...)` that replays the counterexample. |
| `report: RunReport` | Counts, statistics, and the raw failures. |

### `RunReport`

| Field | Description |
|---|---|
| `valid`, `invalid`, `overrun` | Counts of test cases by status. |
| `calls` | Total calls of the test function. |
| `shrinks` | Successful shrinks. |
| `seed` | The run's random seed. |
| `exit_reason` | Why generation stopped. |
| `failures`, `errors` | The shrunk failures, one per distinct origin, and their messages. |
| `statistics: Statistics` | Events, tables, and coverage from the generate phase. |
| `coverage_error` | Why the coverage requirements failed, if they did. |

### `expect_failure`

```mojo-sig
expect_failure(test: def() raises) raises -> String
```

Runs `test`, which should fail with a proptest failure (a falsifying
example, several distinct failures, or insufficient coverage), and returns
its report. Raises if `test` passes; re-raises any other error
(QuickCheck's `expectFailure`).

## Debugging

### `before_minimal_test_case`

```mojo-sig
before_minimal_test_case(name: String)
```

Called just before the final replay of each shrunk failure, and before a
`reproduce=` replay. It does nothing; it's a place for a debugger
breakpoint. `name` is the test's location.

## Failure messages

| Message starts with | Meaning |
|---|---|
| `Falsifying example (location):` | The test failed; the shrunk input follows. |
| `proptest found N distinct failures.` | Several bugs, each reported in turn. |
| `Falsifying explicit example` | An explicit example failed. |
| `Insufficient coverage` | A coverage requirement failed under `check_coverage`. |
| `FailedHealthCheck:` | A health check failed; see [Suppress a health check](../how-to/suppress-healthchecks.md). |
| `DeadlineExceeded` | An example ran longer than the `deadline`. |
| `Flaky:` | A failure didn't reproduce, a test case ended differently when run again, or timings were unreliable. |
| `FlakyStrategyDefinition:` | Data generation wasn't deterministic. |
| `DidNotReproduce:` | The `reproduce=` example no longer fails. |
| `NoSuchExample` | `find` found no value satisfying its condition. |
| `InvalidArgument:` | A strategy was given invalid arguments. |
