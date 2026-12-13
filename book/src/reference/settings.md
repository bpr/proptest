# Settings

## `Settings`

```mojo-sig
Settings(
    *,
    max_examples: Int = 100,
    seed: Optional[UInt64] = None,
    derandomize: Bool = False,
    database: Optional[String] = ".proptest/examples",
    database_key: String = "",
    phases: Phases = Phases(),
    verbosity: Verbosity = Verbosity.normal,
    report_multiple_bugs: Bool = True,
    suppress_health_check: List[HealthCheck] = [],
    stateful_step_count: Int = 50,
    max_shrinks: Int = 500,
    print_blob: Bool = False,
    deadline: Optional[Float64] = 200.0,
    reproduce: Optional[String] = None,
    show_statistics: Bool = False,
    check_coverage: Optional[Confidence] = None,
    fork: Bool = False,
    timeout: Optional[Float64] = None,
    dictionary: Dictionary = Dictionary(),
    workers: Int = 1,
    max_test_case_size: Optional[Int] = 8192,
)
```

| Setting | Description |
|---|---|
| `max_examples` | How many valid test cases to run before passing. |
| `seed` | The random seed. Random for each run when unset. |
| `derandomize` | Derive the seed from the test's database key, so every run of the test is the same. |
| `database` | The directory for saved failures; `None` disables the database. |
| `database_key` | The test's key in the database. Filled in from the test's source location when empty. |
| `phases` | Which phases of the run are enabled; see `Phases`. |
| `verbosity` | How much to print; see `Verbosity`. |
| `report_multiple_bugs` | Report every distinct failure found, rather than just one. |
| `suppress_health_check` | Health checks not to run. |
| `stateful_step_count` | The maximum number of steps in a state machine program. |
| `max_shrinks` | Stop shrinking after this many successful shrinks. The report then says the example may not be minimal, and the next run (with the database on) shrinks it further. |
| `print_blob` | Include a `reproduce=` blob in failure reports. |
| `deadline` | Fail a test case whose body (not counting data generation) takes longer than this many milliseconds. `None` disables it. In stateful tests it applies to each step. |
| `reproduce` | A blob from a failure report: replay exactly that test case, without searching or shrinking (Hypothesis's `@reproduce_failure`). |
| `show_statistics` | Print the run's statistics: events, tables, and coverage. |
| `fork` | Run each test case in a child process, so that a crash (a segfault, an abort, a sanitizer report) fails the test case and is shrunk instead of ending the run. See [Test code that crashes](../how-to/crashes.md). |
| `timeout` | Kill a test case that runs longer than this many milliseconds, and fail it with `Timeout`. Implies `fork`. |
| `dictionary` | Tokens the inputs are likely to need: generation occasionally returns one whole, and `fuzz` inserts them into strings and byte strings. A list of strings converts to a `Dictionary`. See [Use a dictionary](../how-to/fuzzing.md#use-a-dictionary). |
| `workers` | Run the generate phase in this many `fork()`ed processes at once, each with its own seed and a share of `max_examples`; 0 means one per physical core. The main process shrinks the failure, trying this many shrink steps, and explain-phase variations, at once (in `fork()`ed processes) when test cases take 5 ms or more. See [Run slow tests in parallel](../how-to/parallel.md). |
| `max_test_case_size` | The most a test case may draw, by Hypothesis's measure: about one unit per byte of the values drawn (a boolean takes 1, a float 9, an integer 2 to 18, a string about its length in UTF-8 bytes). A test case that reaches it is abandoned as an overrun. The default, 8192, is Hypothesis's fixed limit, about 900 floats. Raise it for tests that need larger inputs, such as big arrays; `None` removes the limit. |
| `check_coverage` | Check `cover` requirements statistically, generating past `max_examples` until they're settled, and fail if one isn't met (QuickCheck's `checkCoverage`). |

## Environment variables

Settings that a test leaves at their defaults can be changed from the
environment, like a Hypothesis settings profile. A value set in the code
always wins.

| Variable | Setting | Values |
|---|---|---|
| `PROPTEST_MAX_EXAMPLES` | `max_examples` | an integer |
| `PROPTEST_SEED` | `seed` | an integer |
| `PROPTEST_VERBOSITY` | `verbosity` | `quiet`, `normal`, `verbose`, `debug` |
| `PROPTEST_DATABASE` | `database` | a directory, or `none` |
| `PROPTEST_FORK` | `fork` | `1` or `true` |
| `PROPTEST_TIMEOUT` | `timeout` | milliseconds |
| `PROPTEST_WORKERS` | `workers` | an integer (0: one per physical core) |
| `PROPTEST_PROFILE` | the CI profile | `ci` (always apply it) or `default` (never) |

A malformed value, such as `PROPTEST_MAX_EXAMPLES=lots` or
`PROPTEST_VERBOSITY=loud`, makes the test fail with an `InvalidArgument`
error naming the variable, even if the test sets that setting itself.

On a CI server, proptest applies a CI profile, after Hypothesis's, to the
settings a test leaves at their defaults:

| Setting | In CI |
|---|---|
| `database` | `None` |
| `deadline` | `None` |
| `print_blob` | `True` |
| `suppress_health_check` | adds `HealthCheck.too_slow` |

A `PROPTEST_*` variable wins over the profile: `PROPTEST_DATABASE=dir`
keeps a database in CI. Unlike Hypothesis's profile, it doesn't
derandomize: each CI run still uses a fresh seed. proptest detects CI
from the variables Hypothesis looks for: `CI` (GitHub Actions, GitLab,
Travis CI, and most others), `TF_BUILD=true`, `BUILDKITE=true`,
`CIRCLECI=true`, `CIRRUS_CI=true`, `GITHUB_ACTIONS=true`, `GITLAB_CI`,
`CODEBUILD_BUILD_ID`, `HEROKU_TEST_RUN_ID`, `TEAMCITY_VERSION`, and
`bamboo.buildKey`.

`settings.with_env_overrides()` returns the settings with these applied
(it raises for a malformed value); the test runners call it for you.

## `Dictionary`

```mojo-sig
struct Dictionary(Copyable, Sized, Writable)
load_dictionary(path: String) raises -> Dictionary
parse_dictionary(text: String, name: String = "<string>") raises -> Dictionary
```

Tokens for `Settings.dictionary`, kept as bytes. `Dictionary()` is
empty, and `Dictionary(["GET", "POST"])` (or a list literal where a
`Dictionary` is expected) holds those strings. `d.add(token)`,
`d.add_bytes(span)` and `d.add(other)` add tokens, skipping ones it
already has; `d.tokens` lists them. `load_dictionary` and
`parse_dictionary` read the AFL++/libFuzzer format: one token per line,
written `"value"` or `name="value"` (or `name@level="value"`), with
`\\`, `\"` and `\xNN` escapes; blank lines and `#` comments are
skipped, and a malformed line raises an error naming it.

## `Phases`

```mojo-sig
Phases(*, explicit=True, reuse=True, generate=True, target=True, shrink=True, explain=True)
```

| Phase | Description |
|---|---|
| `explicit` | Run explicit examples. |
| `reuse` | Replay failures saved in the database. |
| `generate` | Generate new test cases. |
| `target` | Hill-climb on `data.target` scores. |
| `shrink` | Shrink failing test cases. |
| `explain` | After shrinking, find arguments that can vary without changing the failure, and mark them in the report. |

## `Verbosity`

| Value | Prints |
|---|---|
| `Verbosity.quiet` | Nothing beyond failures. Coverage warnings are suppressed. |
| `Verbosity.normal` | Failure reports, and warnings about unmet coverage. |
| `Verbosity.verbose` | Also each run's counts and seed, the statistics, and reproduce blobs. |
| `Verbosity.debug` | Also every test case, every shrink, and shrink pass statistics. |

## `HealthCheck`

| Value | Fails when |
|---|---|
| `HealthCheck.filter_too_much` | Most test cases are rejected. |
| `HealthCheck.data_too_large` | Many test cases exceed `max_test_case_size`. |
| `HealthCheck.too_slow` | Generating data is too slow. |
| `HealthCheck.large_base_example` | The simplest input is very large. |

See [Suppress a health check](../how-to/suppress-healthchecks.md).

## `Confidence`

```mojo-sig
Confidence(*, certainty: Float64 = 1e9, tolerance: Float64 = 0.9)
```

How sure a coverage check must be (QuickCheck's `Confidence`). A
requirement of `p`% passes once proptest is confident the true share is at
least `tolerance × p`%, and fails once it is confident the share is below
`p`%. Each conclusion is wrong with probability about `1 / certainty`.
