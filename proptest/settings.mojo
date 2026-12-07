# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Settings that control a property-based test run.

Port of `hypothesis._settings`. Hypothesis's settings are a decorator with
profiles; proptest's are a plain struct passed to `given(...)`:

```mojo
given(integers(), test, settings=Settings(max_examples=1000))
```

Supported: `max_examples`, `seed`/`derandomize`, `database`, `phases`,
`verbosity`, `report_multiple_bugs`, `suppress_health_check`,
`stateful_step_count`, `max_shrinks`, `deadline`, `reproduce`,
`show_statistics`, `check_coverage` (from QuickCheck) and
`max_test_case_size` (Hypothesis's fixed `BUFFER_SIZE`). Not
supported: `backend`. Settings left at their defaults can be changed through
environment variables (like a Hypothesis settings profile):
`PROPTEST_MAX_EXAMPLES`, `PROPTEST_SEED`, `PROPTEST_VERBOSITY`
(`quiet`, `normal`, `verbose`, `debug`), `PROPTEST_DATABASE`
(a directory, or `none` to disable it), `PROPTEST_FORK` (`1`),
`PROPTEST_TIMEOUT` (milliseconds), and `PROPTEST_WORKERS`; a malformed
value raises `InvalidArgument`. On a CI server (Hypothesis's `is_in_ci`),
the CI profile also applies to settings left at their defaults: no
database, no deadline, `print_blob`, and no `too_slow` health check.
`PROPTEST_PROFILE` is `ci` to apply it anywhere or `default` to never
apply it.
"""

from std.os import getenv
from std.sys.info import num_physical_cores

from proptest.dictionary import Dictionary


struct Verbosity(
    Comparable, Copyable, Equatable, TrivialRegisterPassable, Writable
):
    """How much a test run prints."""

    var value: Int
    comptime quiet = Verbosity(0)
    comptime normal = Verbosity(1)
    comptime verbose = Verbosity(2)
    comptime debug = Verbosity(3)

    def __init__(out self, value: Int):
        self.value = value

    def __eq__(self, other: Self) -> Bool:
        return self.value == other.value

    def __lt__(self, other: Self) -> Bool:
        return self.value < other.value

    def write_to(self, mut writer: Some[Writer]):
        if self.value == 0:
            writer.write("quiet")
        elif self.value == 1:
            writer.write("normal")
        elif self.value == 2:
            writer.write("verbose")
        else:
            writer.write("debug")


struct Phases(Copyable, Writable):
    """Which phases of a test run are enabled (Hypothesis's `Phase`)."""

    var explicit: Bool
    """Run the examples given with `examples=`."""
    var reuse: Bool
    """Replay failing examples saved in the database."""
    var generate: Bool
    """Generate new examples."""
    var target: Bool
    """Hill-climb on `data.target(...)` scores."""
    var shrink: Bool
    """Shrink failing examples."""
    var explain: Bool
    """After shrinking, find arguments that can vary without changing the
    failure, and say so in the report."""

    def __init__(
        out self,
        *,
        explicit: Bool = True,
        reuse: Bool = True,
        generate: Bool = True,
        target: Bool = True,
        shrink: Bool = True,
        explain: Bool = True,
    ):
        self.explicit = explicit
        self.reuse = reuse
        self.generate = generate
        self.target = target
        self.shrink = shrink
        self.explain = explain

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "Phases(explicit=",
            self.explicit,
            ", reuse=",
            self.reuse,
            ", generate=",
            self.generate,
            ", target=",
            self.target,
            ", shrink=",
            self.shrink,
            ", explain=",
            self.explain,
            ")",
        )


struct HealthCheck(Copyable, Equatable, TrivialRegisterPassable, Writable):
    """Health checks that can be suppressed."""

    var value: Int
    comptime filter_too_much = HealthCheck(0)
    comptime data_too_large = HealthCheck(1)
    comptime large_base_example = HealthCheck(2)
    comptime too_slow = HealthCheck(3)

    def __init__(out self, value: Int):
        self.value = value

    def __eq__(self, other: Self) -> Bool:
        return self.value == other.value

    def write_to(self, mut writer: Some[Writer]):
        if self.value == 0:
            writer.write("filter_too_much")
        elif self.value == 1:
            writer.write("data_too_large")
        elif self.value == 2:
            writer.write("large_base_example")
        else:
            writer.write("too_slow")


struct Confidence(Copyable, TrivialRegisterPassable, Writable):
    """How sure a coverage check must be (QuickCheck's `Confidence`).

    A requirement passes once proptest is confident it holds at least
    `tolerance` times over, and fails once it is confident it doesn't hold;
    each conclusion is wrong with probability about `1 / certainty`."""

    var certainty: Float64
    var tolerance: Float64

    def __init__(
        out self, *, certainty: Float64 = 1e9, tolerance: Float64 = 0.9
    ):
        self.certainty = certainty
        self.tolerance = tolerance

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "Confidence(certainty=",
            self.certainty,
            ", tolerance=",
            self.tolerance,
            ")",
        )


comptime DEFAULT_DATABASE = ".proptest/examples"
comptime BUFFER_SIZE = 8 * 1024
"""The default `Settings.max_test_case_size` (Hypothesis's `BUFFER_SIZE`)."""


comptime _UNSET = "\x00unset"


def _env(name: String) -> Optional[String]:
    """The variable's value, or None if it isn't set or is empty."""
    var v = getenv(name, _UNSET)
    if v == _UNSET or v.byte_length() == 0:
        return None
    return v^


def _malformed(name: String, value: String, expected: String) raises -> Never:
    raise Error(
        "InvalidArgument: ",
        name,
        "=",
        repr(value),
        " is malformed: expected ",
        expected,
    )


def _env_int(
    name: String, minimum: Int, expected: String
) raises -> Optional[Int]:
    """The variable as an integer of at least `minimum`, or None if it
    isn't set; raises `InvalidArgument` if it isn't such an integer."""
    var v = _env(name)
    if not v:
        return None
    var n: Int
    try:
        n = Int(v.value())
    except:
        _malformed(name, v.value(), expected)
    if n < minimum:
        _malformed(name, v.value(), expected)
    return n


def is_in_ci() -> Bool:
    """Whether the process seems to run on a CI server (Hypothesis's
    `is_in_ci`): one of the variables CI services set is present."""
    # Variables that CI services set, and the value each must have (empty:
    # any value), as in Hypothesis's `_CI_VARS`.
    var ci_vars: List[Tuple[String, String]] = [
        ("CI", ""),  # GitHub Actions, Travis CI, AppVeyor, and others
        ("__TOX_ENVIRONMENT_VARIABLE_ORIGINAL_CI", ""),
        ("TF_BUILD", "true"),  # Azure Pipelines
        ("bamboo.buildKey", ""),  # Bamboo
        ("BUILDKITE", "true"),
        ("CIRCLECI", "true"),
        ("CIRRUS_CI", "true"),
        ("CODEBUILD_BUILD_ID", ""),  # AWS CodeBuild
        ("GITHUB_ACTIONS", "true"),
        ("GITLAB_CI", ""),
        ("HEROKU_TEST_RUN_ID", ""),  # Heroku CI
        ("TEAMCITY_VERSION", ""),
    ]
    for var_ in ci_vars:
        var v = getenv(var_[0], _UNSET)
        if v != _UNSET and (var_[1] == "" or v == var_[1]):
            return True
    return False


struct Settings(Copyable, Writable):
    """Configuration for one property-based test."""

    var max_examples: Int
    """How many valid examples to try before passing."""
    var seed: Optional[UInt64]
    """Seed for the random generator (random per run when unset)."""
    var derandomize: Bool
    """Use a seed derived from the test's database key, so runs repeat."""
    var database: Optional[String]
    """Directory for saved failing examples (`None` disables it)."""
    var database_key: String
    """Identifies the test in the database; `given` fills this in from the
    calling location when it is empty."""
    var phases: Phases
    var verbosity: Verbosity
    var report_multiple_bugs: Bool
    """Report every distinct failure found, not just one."""
    var suppress_health_check: List[HealthCheck]
    var stateful_step_count: Int
    """Maximum number of steps in a stateful test run."""
    var max_shrinks: Int
    """Stop shrinking after this many successful shrinks."""
    var print_blob: Bool
    """Print a blob that `reproduce=` accepts, to replay the failure."""
    var deadline: Optional[Float64]
    """Fail examples whose test body takes longer than this many
    milliseconds (Hypothesis's default is 200 ms; `None` disables it).
    Time spent drawing data is not counted."""
    var reproduce: Optional[String]
    """A blob printed with a failure: replay exactly that example instead of
    searching (Hypothesis's `@reproduce_failure`)."""
    var show_statistics: Bool
    """Print the run's statistics: events, tables and coverage
    (Hypothesis's `--hypothesis-show-statistics`). Also printed at
    verbose verbosity."""
    var check_coverage: Optional[Confidence]
    """Check `cover` requirements statistically: keep generating past
    `max_examples` until each is known to hold or not, and fail if one
    doesn't (QuickCheck's `checkCoverage`)."""
    var fork: Bool
    """Run each test case in a child process (`fork()`), so that a test
    that crashes (a segfault, an abort, a sanitizer report) fails like any
    other and is shrunk, instead of ending the run (Rust proptest's
    `fork`). Side effects of the test don't reach the parent process.
    POSIX only."""
    var timeout: Optional[Float64]
    """Fail test cases that run longer than this many milliseconds,
    counting the whole test case (drawing included), by killing the child
    process that runs it; implies `fork`. Unlike `deadline`, this catches
    tests that never finish."""
    var workers: Int
    """Generate test cases in this many processes at once (`fork()`ed
    workers, each with its own seed and a share of `max_examples`); 0
    means one per physical core. The first failure stops the other
    workers, and this process shrinks it; once the test cases being
    shrunk take 5 ms or more each, the shrinker also tries that many
    steps, and the explain phase that many variations, at once, in forked
    processes. Speeds up tests whose test cases
    are slow (milliseconds or more each): see
    `docs/differences-from-hypothesis.md`. Not used with
    `check_coverage`, `reproduce=`, or by the fuzz loop. POSIX only."""
    var max_test_case_size: Optional[Int]
    """The most a test case may draw, measured as Hypothesis measures it:
    about one unit per byte of the values drawn (a boolean takes 1, a
    float 9, an integer 2 to 18 by its magnitude, a string or byte string
    1 to 3 plus its length in UTF-8 bytes). A test case that reaches it is
    abandoned as an overrun, and many overruns fail the `data_too_large`
    health check. The default, 8192, is Hypothesis's `BUFFER_SIZE`: about
    900 floats. Raise it for tests that need bigger inputs (arrays,
    generated programs); `None` removes the limit (as libhegel's
    `unbounded_choices` does), at the cost of the memory to record every
    choice."""
    var dictionary: Dictionary
    """Tokens the inputs are likely to need (keywords, magic bytes,
    numbers): generation occasionally returns one, and `fuzz` inserts them
    into strings and byte strings (AFL++'s and libFuzzer's dictionaries).
    A list of strings converts; `load_dictionary` reads a `.dict` file."""

    def __init__(
        out self,
        *,
        max_examples: Int = 100,
        seed: Optional[UInt64] = None,
        derandomize: Bool = False,
        database: Optional[String] = String(DEFAULT_DATABASE),
        database_key: String = "",
        var phases: Phases = Phases(),
        verbosity: Verbosity = Verbosity.normal,
        report_multiple_bugs: Bool = True,
        var suppress_health_check: List[HealthCheck] = List[HealthCheck](),
        stateful_step_count: Int = 50,
        max_shrinks: Int = 500,
        print_blob: Bool = False,
        deadline: Optional[Float64] = 200.0,
        reproduce: Optional[String] = None,
        show_statistics: Bool = False,
        var check_coverage: Optional[Confidence] = None,
        fork: Bool = False,
        timeout: Optional[Float64] = None,
        var dictionary: Dictionary = Dictionary(),
        workers: Int = 1,
        max_test_case_size: Optional[Int] = BUFFER_SIZE,
    ):
        self.max_examples = max_examples
        self.seed = seed
        self.derandomize = derandomize
        self.database = database
        self.database_key = database_key
        self.phases = phases^
        self.verbosity = verbosity
        self.report_multiple_bugs = report_multiple_bugs
        self.suppress_health_check = suppress_health_check^
        self.stateful_step_count = stateful_step_count
        self.max_shrinks = max_shrinks
        self.print_blob = print_blob
        self.deadline = deadline
        self.reproduce = reproduce
        self.show_statistics = show_statistics
        self.check_coverage = check_coverage^
        self.fork = fork
        self.timeout = timeout
        self.dictionary = dictionary^
        self.workers = workers
        self.max_test_case_size = max_test_case_size

    def forks(self) -> Bool:
        """Whether test cases run in child processes."""
        return self.fork or Bool(self.timeout)

    def worker_count(self) -> Int:
        """How many processes generate test cases, or try shrink steps,
        at once (`workers`, with 0 as the number of physical cores)."""
        if self.workers == 0:
            return max(num_physical_cores(), 1)
        return max(self.workers, 1)

    def with_env_overrides(self) raises -> Self:
        """These settings, updated from `PROPTEST_*` environment variables
        and, on a CI server, the CI profile.

        Like a Hypothesis settings profile, the environment only changes
        settings that are still at their defaults: a value set explicitly in
        the code wins. A `PROPTEST_*` variable wins over the CI profile.

        Raises `InvalidArgument` naming the variable if one is malformed,
        even when the code's own setting means it isn't used."""
        var s = self.copy()
        var me = _env_int("PROPTEST_MAX_EXAMPLES", 1, "a positive integer")
        if me and s.max_examples == 100:
            s.max_examples = me.value()
        var seed = _env_int("PROPTEST_SEED", 0, "a non-negative integer")
        if seed and not s.seed:
            s.seed = UInt64(seed.value())
        var v = _env("PROPTEST_VERBOSITY")
        if v:
            var level: Verbosity
            if v.value() == "quiet":
                level = Verbosity.quiet
            elif v.value() == "normal":
                level = Verbosity.normal
            elif v.value() == "verbose":
                level = Verbosity.verbose
            elif v.value() == "debug":
                level = Verbosity.debug
            else:
                _malformed(
                    "PROPTEST_VERBOSITY",
                    v.value(),
                    "quiet, normal, verbose or debug",
                )
            if s.verbosity == Verbosity.normal:
                s.verbosity = level
        var fork = _env("PROPTEST_FORK")
        if fork:
            var f = fork.value()
            if f == "1" or f == "true":
                s.fork = True
            elif f != "0" and f != "false":
                _malformed("PROPTEST_FORK", f, "1, true, 0 or false")
        var timeout = _env("PROPTEST_TIMEOUT")
        if timeout:
            var t = Float64(-1.0)
            try:
                t = Float64(timeout.value())
            except:
                pass
            if not (t > 0 and t < Float64.max):
                _malformed(
                    "PROPTEST_TIMEOUT",
                    timeout.value(),
                    "a positive number of milliseconds",
                )
            if not s.timeout:
                s.timeout = t
        var workers = _env_int("PROPTEST_WORKERS", 0, "a non-negative integer")
        if workers and s.workers == 1:
            s.workers = workers.value()
        var db = _env("PROPTEST_DATABASE")
        if db and s.database and s.database.value() == DEFAULT_DATABASE:
            if db.value() == "none" or db.value() == "None":
                s.database = None
            else:
                s.database = db.value()
        var profile = _env("PROPTEST_PROFILE")
        var ci: Bool
        if not profile:
            ci = is_in_ci()
        elif profile.value() == "ci":
            ci = True
        elif profile.value() == "default":
            ci = False
        else:
            _malformed("PROPTEST_PROFILE", profile.value(), "ci or default")
        if ci:
            s._apply_ci_profile(keep_database=Bool(db))
        return s^

    def _apply_ci_profile(mut self, *, keep_database: Bool):
        """Hypothesis's `ci` profile, for the settings still at their
        defaults: no database (nothing persists between CI jobs), no
        deadline (shared machines are slow and noisy), a reproduce blob in
        every failure report, and no `too_slow` health check. Unlike
        Hypothesis's, it keeps fresh seeds: each CI run explores new
        inputs. `keep_database` is set when `PROPTEST_DATABASE` chose the
        database, even the default one."""
        if (
            not keep_database
            and self.database
            and self.database.value() == DEFAULT_DATABASE
        ):
            self.database = None
        if self.deadline and self.deadline.value() == 200.0:
            self.deadline = None
        self.print_blob = True
        if not self.suppressed(HealthCheck.too_slow):
            self.suppress_health_check.append(HealthCheck.too_slow)

    def max_length(self) -> Int:
        """`max_test_case_size`, with `Int.max` for no limit."""
        if self.max_test_case_size:
            return self.max_test_case_size.value()
        return Int.max

    def deadline_ns(self) -> Int:
        """The deadline in nanoseconds, or -1 if there is none."""
        if self.deadline:
            return Int(self.deadline.value() * 1_000_000)
        return -1

    def suppressed(self, hc: HealthCheck) -> Bool:
        for h in self.suppress_health_check:
            if h == hc:
                return True
        return False

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "Settings(max_examples=",
            self.max_examples,
            ", derandomize=",
            self.derandomize,
            ", verbosity=",
            self.verbosity,
            ", ",
            self.phases,
            ")",
        )
