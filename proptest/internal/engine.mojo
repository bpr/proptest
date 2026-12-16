# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""The test runner: generation, the database, targeting and shrinking.

Port of `hypothesis.internal.conjecture.engine.ConjectureRunner` (with parts
of `optimiser.py`). A run proceeds in phases:

1. **reuse**: replay failing examples saved in the database;
2. **generate**: run the simplest example, then random ones, each followed
   by a few *mutations* that duplicate a span's choices elsewhere;
3. **target**: hill-climb on scores reported with `data.target(...)`;
4. **shrink**: minimize each distinct failure (see `shrinker.mojo`).

Differences from Hypothesis: there is no `DataTree`, so novelty is
approximated by the result cache (a run that repeats an already-seen
choice sequence is counted as a duplicate, and many consecutive
duplicates end generation as "exhausted"); there are no deadlines, and
no alternative backends.
"""

from std.memory import ArcPointer, MutOpaquePointer
from std.memory.alloc import unsafe_alloc
from std.collections import Dict, Set
from std.time import perf_counter_ns
from std.hash import hash

from proptest.internal.choice import (
    ChoiceValue,
    ChoiceNode,
    Constraints,
    INTEGER,
    FLOAT,
    BOOLEAN,
    BYTES,
    sort_key_less,
    choice_permitted,
)
from proptest.internal.data import (
    ConjectureData,
    ConjectureResult,
    Result,
    Status,
    is_stop_test,
    is_unsatisfied_assumption,
    signature_of,
    signed_message,
    SIGNATURE_PREFIX,
)
from proptest.internal.provider import Provider, Constants
from proptest.internal.random import Random
from proptest.internal.shrinking import find_integer
from proptest.internal.floats import neg_inf
from proptest.settings import Settings, Verbosity, HealthCheck
from proptest.database import (
    ExampleDatabase,
    choices_to_string,
    choices_from_string,
)
from proptest.internal.datatree import DataTree, ReplayConflict
from proptest.internal.fork import (
    ForkLog,
    LogReader,
    LOG_SIZE,
    SIGALRM,
    map_shared,
    unmap_shared,
    fork_process,
    wait_process,
    prepare_child,
    exit_child,
    exited,
    exit_code,
    term_signal,
    signal_name,
)
from proptest.internal.pareto import ParetoFront
from proptest.internal.statistics import (
    Statistics,
    Measure,
    MAX_MEASURE_SAMPLES,
    COVERAGE_UNDECIDED,
    COVERAGE_SUFFICIENT,
    COVERAGE_INSUFFICIENT,
)

comptime CACHE_SIZE = 10000
"""The most test cases the result cache holds (Hypothesis's `CACHE_SIZE`)."""
comptime CACHE_CHOICES = 500_000
"""The most choices the result cache's keys hold in all: a test case that
makes thousands of choices keeps a result of hundreds of kilobytes, so
10000 of them could fill the memory. Hypothesis has no such bound."""
comptime MIN_TEST_CALLS = 10
comptime MAX_SHRINKING_SECONDS = 300
"""How long shrinking may take in one run, for all its failures together
(Hypothesis's `MAX_SHRINKING_SECONDS`)."""
comptime MORE_BUGS_SECONDS = 10
"""How long after the first failure to keep looking for other bugs
(Hypothesis's limit in `should_generate_more`)."""
comptime INVALID_THRESHOLD_BASE = 458
"""With `INVALID_PER_VALID`, when to stop for too many invalid test cases:
once there are more than `INVALID_THRESHOLD_BASE + INVALID_PER_VALID *
valid`, it is 99% certain that under 1% of test cases are valid
(Hypothesis's `_invalid_thresholds(r=0.01, c=0.99)`: the base is
ceil(log(0.01) / log(0.99)) - 1)."""
comptime INVALID_PER_VALID = 100


def interesting_origin(msg: String) -> String:
    """A key identifying "the same bug" across test cases.

    Hypothesis uses the exception type and the location it was raised from.
    Mojo errors carry only a message, but the standard `assert_*` functions
    (and `proptest.fail`) prefix it with `At <file>:<line>:<col>: `, so the
    origin is that location plus the error kind, ignoring the rest of the
    message (which usually contains the failing values). Errors without a
    location all share one origin. A failure the test named
    (`ConjectureData.signature`, `fail(msg, signature=...)`) has that
    name as its origin, wherever it was raised.
    """
    var name = signature_of(msg)
    if name:
        return String(SIGNATURE_PREFIX, name.value(), '"')
    if msg.startswith("At "):
        # "At path:line:col: Kind: details" -> "At path:line:col: Kind"
        var parts = msg.split(": ")
        if len(parts) >= 2:
            var kind = String(parts[1]).split(":")[0]
            return String(parts[0], ": ", kind)
        return msg
    if msg.startswith("Unsatisfiable") or msg.startswith("FailedHealthCheck"):
        return msg
    if msg.startswith("DeadlineExceeded"):
        return "DeadlineExceeded"
    return "Error"


comptime _INVALID_PREFIX = "invalid because: "

comptime COVERAGE_MAX_EXAMPLES = 100_000
"""Give up deciding coverage after this many valid examples; the observed
share then decides."""


struct RunReport(Copyable):
    """What a run found."""

    var failures: List[Result]
    """The shrunk failing examples, one per distinct origin."""
    var errors: List[String]
    """The error message each failure raised (parallel to `failures`)."""
    var valid: Int
    var invalid: Int
    var overrun: Int
    var calls: Int
    var shrinks: Int
    var exit_reason: String
    var seed: UInt64
    var statistics: Statistics
    """Events, tables and coverage seen in the generate phase."""
    var coverage_error: String
    """Why the coverage requirements failed (empty if they didn't)."""

    def __init__(out self):
        self.failures = List[Result]()
        self.errors = List[String]()
        self.valid = 0
        self.invalid = 0
        self.overrun = 0
        self.calls = 0
        self.shrinks = 0
        self.exit_reason = String()
        self.seed = 0
        self.statistics = Statistics()
        self.coverage_error = String()


comptime _ErasedPtr = MutOpaquePointer[MutUntrackedOrigin]


struct TestFunction(Movable):
    """A test function, `def(mut ConjectureData) raises`, whose closure type
    has been erased (as `BoxedStrategy` erases a strategy's). The runner
    and the shrinker hold one, so they compile once rather than once for
    each test closure.

    It owns the closure on the heap, which hides the closure's origins from
    the compiler: what the closure captures by reference must outlive it.
    """

    var _ptr: _ErasedPtr
    var _call: def(_ErasedPtr, mut ConjectureData) thin raises
    var _free: def(_ErasedPtr) thin

    def __init__[F: def(mut ConjectureData) raises](out self, var test_fn: F):
        def call_(p: _ErasedPtr, mut data: ConjectureData) raises:
            p.unsafe_bitcast[F]()[](data)

        def free_(p: _ErasedPtr):
            var q = p.unsafe_bitcast[F]()
            _ = q.unsafe_take_pointee()
            q.unsafe_free()

        var q = unsafe_alloc[F](1)
        q.unsafe_write(test_fn^)
        self._ptr = q.unsafe_bitcast[NoneType]()
        self._call = call_
        self._free = free_

    def __deinit__(deinit self):
        self._free(self._ptr)

    def __call__(self, mut data: ConjectureData) raises:
        self._call(self._ptr, data)


struct ConjectureRunner(Movable):
    """Runs a test function repeatedly, looking for and minimizing failures."""

    var test_fn: TestFunction
    var settings: Settings
    var random: Random
    var seed: UInt64
    var constants: ArcPointer[Constants]
    var cache: Dict[List[ChoiceValue], Result]
    var cache_choices: Int
    """The choices in the cache's keys, bounded by `CACHE_CHOICES`."""
    var call_count: Int
    var valid_count: Int
    var invalid_count: Int
    var overrun_count: Int
    var duplicate_count: Int
    var consecutive_duplicates: Int
    var misaligned_count: Int
    var next_id: Int
    var interesting: Dict[String, Result]
    """The simplest failing example found so far, per origin."""
    var interesting_errors: Dict[String, String]
    var origins: List[String]
    var first_bug_found_at: Int
    var first_bug_found_ns: Int
    """When the first failure was found (`perf_counter_ns`), -1 before."""
    var finish_shrinking_ns: Int
    """When shrinking must stop (`perf_counter_ns`): set when the shrink
    phase starts, so the limit is for the whole run. -1 outside it."""
    var shrink_time_exceeded: Bool
    """Shrinking stopped at `finish_shrinking_ns`."""
    var last_bug_found_at: Int
    var best_targets: Dict[String, Result]
    var db: Optional[ExampleDatabase]
    var db_key: String
    var exit_reason: String
    var reused_exact: Bool
    """Every failure the database gave back replayed exactly, so an
    earlier run shrank it: don't generate or shrink again (Hypothesis's
    `reused_previously_shrunk_test_case`)."""
    var shrinks: Int
    var health_check_done: Bool
    var health_overruns: Int
    """Overruns from data too large (not from choice limits)."""
    var health_draw_ns: Int
    """Time spent generating data while the health checks are running."""
    var flaky_strategy: String
    """Set when data generation was found to be non-deterministic."""
    var flaky_replay: String
    """Set when a test case ended differently from an earlier one with the
    same choices: the error `check_flaky` raises."""
    var start_ns: Int
    var tree: DataTree
    var tree_provider: Provider
    var saved: List[List[ChoiceValue]]
    """Choice sequences saved to the database during this run."""
    var arg_comments: Dict[String, Dict[Int, String]]
    """Explain-phase comments for each origin's final example."""
    var explain_notes: Dict[String, String]
    var front: Optional[ParetoFront]
    """The Pareto front of targeted test cases (kept only with a
    database, as in Hypothesis)."""
    var invalid_reasons: Dict[String, Int]
    """How often each `mark_invalid` reason (filters, `filter(reason=)`)
    rejected a test case."""
    var stats: Statistics
    var collecting_stats: Bool
    """Count test cases into `stats` (only in the generate phase)."""
    var next_optimize_at: Int
    """The valid test case count at which the next targeting pass runs
    (Hypothesis's `_next_optimise_at`; `Int.max` for never)."""
    var target_valid_spent: Int
    """Valid test cases spent in targeting passes so far."""
    var scores_at_last_pass: Optional[Dict[String, Float64]]
    """The best score of each target when the last pass ended."""
    var target_max_valid: Int
    """The current pass stops at this many valid test cases (-1: no
    limit but the run's)."""
    var coverage_next_check: Int
    var coverage_verdict: Int
    var fork_warned: Bool
    var stop_addr: Int
    """In a worker (`Settings.workers`), the address of the flag in
    shared memory that the first worker to find a failure sets, so that
    the others stop; 0 otherwise."""
    var stop_seen_at: Int
    """`call_count` when this worker first saw the flag set (-1 before)."""
    var call_log: Int
    """If not 0, the shared memory each test case run in this process is
    logged to, as by a forked one (for `Shrinker.parallel_step`)."""
    var call_log_id: Int
    """The id of the test case logged at `call_log`."""
    var last_error: String
    """The error message of the last test case `test_function` ran (empty
    if it didn't fail)."""
    var crash_flag: Int
    """If not 0, the address of the flag that tells the crash handler a
    test case is running in this process (see `internal/crash.mojo`)."""

    def __init__[
        F: def(mut ConjectureData) raises
    ](out self, var test_fn: F, settings: Settings):
        self = Self(TestFunction(test_fn^), settings)

    def __init__(out self, var test_fn: TestFunction, settings: Settings):
        self.test_fn = test_fn^
        self.settings = settings.copy()
        var seed: UInt64
        if settings.seed:
            seed = settings.seed.value()
        elif settings.derandomize:
            seed = UInt64(hash(settings.database_key))
        else:
            var r = Random.from_time()
            seed = r.next_u64()
        self.seed = seed
        self.random = Random(seed)
        self.constants = ArcPointer(Constants())
        self.constants[].use_dictionary(settings.dictionary)
        self.tree = DataTree()
        self.saved = List[List[ChoiceValue]]()
        self.arg_comments = Dict[String, Dict[Int, String]]()
        self.explain_notes = Dict[String, String]()
        if (
            settings.database
            and not settings.derandomize
            and settings.database_key.byte_length() > 0
        ):
            self.front = ParetoFront(Random(seed ^ 0x9E3779B97F4A7C15))
        else:
            self.front = None
        self.tree_provider = Provider(
            Random(seed ^ 0x5DEECE66D), self.constants
        )
        self.cache = Dict[List[ChoiceValue], Result]()
        self.cache_choices = 0
        self.call_count = 0
        self.valid_count = 0
        self.invalid_count = 0
        self.overrun_count = 0
        self.duplicate_count = 0
        self.consecutive_duplicates = 0
        self.misaligned_count = 0
        self.next_id = 1
        self.interesting = Dict[String, Result]()
        self.interesting_errors = Dict[String, String]()
        self.origins = List[String]()
        self.first_bug_found_at = -1
        self.first_bug_found_ns = -1
        self.finish_shrinking_ns = -1
        self.shrink_time_exceeded = False
        self.last_bug_found_at = -1
        self.best_targets = Dict[String, Result]()
        if settings.database and not settings.derandomize:
            self.db = ExampleDatabase(settings.database.value())
        else:
            self.db = None
        self.db_key = settings.database_key
        self.exit_reason = String()
        self.reused_exact = False
        self.shrinks = 0
        self.health_check_done = False
        self.health_overruns = 0
        self.health_draw_ns = 0
        self.flaky_strategy = String()
        self.flaky_replay = String()
        self.start_ns = perf_counter_ns()
        self.invalid_reasons = Dict[String, Int]()
        self.stats = Statistics()
        self.collecting_stats = False
        self.next_optimize_at = Int.max
        self.target_valid_spent = 0
        self.scores_at_last_pass = None
        self.target_max_valid = -1
        self.coverage_next_check = max(settings.max_examples, 100)
        self.coverage_verdict = COVERAGE_UNDECIDED
        self.fork_warned = False
        self.stop_addr = 0
        self.stop_seen_at = -1
        self.call_log = 0
        self.call_log_id = -1
        self.crash_flag = 0
        self.last_error = String()

    # ===------------------------------------------------------------------=== #
    # Running test cases
    # ===------------------------------------------------------------------=== #

    def debug(self, msg: String):
        if self.settings.verbosity >= Verbosity.debug:
            print(msg)

    def new_data(
        mut self,
        var prefix: List[ChoiceValue],
        *,
        max_choices: Int = -1,
        extend_simplest: Bool = False,
    ) -> ConjectureData:
        var provider = Provider(Random(self.random.next_u64()), self.constants)
        var d = ConjectureData(
            prefix^,
            provider^,
            id=self.next_id,
            max_choices=max_choices,
            extend_simplest=extend_simplest,
            max_length=self.settings.max_length(),
        )
        self.next_id += 1
        return d^

    def execute(mut self, mut data: ConjectureData) -> String:
        """Run the test function on `data` and freeze it. Returns the error
        message if the test failed (status INTERESTING)."""
        self.call_count += 1
        if self.settings.forks():
            var base = map_shared(LOG_SIZE)
            if base != 0:
                var msg = self._execute_forked(data, base)
                unmap_shared(base, LOG_SIZE)
                if msg:
                    return msg.value()
            # no shared memory or no child process: run it here
            if not self.fork_warned:
                self.fork_warned = True
                print("proptest: warning: can't fork; running in-process")
        elif self.call_log != 0:
            _Flag(unsafe_from_address=self.call_log)[] = 0  # record length
            _Flag(unsafe_from_address=self.call_log + 8)[] = 0  # overflowed
            data.fork_log = ForkLog(self.call_log, LOG_SIZE)
            var msg = self._execute_here(data)
            data.log_end(msg)
            data.fork_log = None
            self.call_log_id = data.id
            return msg^
        return self._execute_here(data)

    def load_logged(
        mut self, choices: List[ChoiceValue], base: Int
    ) raises -> Optional[Result]:
        """The test case on `choices` that another process ran and logged
        at `base` (see `call_log`), recorded as if it had run here. None
        if the log doesn't hold a finished test case."""
        var data = self.new_data(choices.copy(), max_choices=len(choices))
        var reader = LogReader(base)
        var msg = data.load_fork_log(reader)
        if not msg or reader.overflowed:
            return None
        var result = Result(data.as_result())
        self._record(result, msg.value())
        if not self._cache_full(len(choices)):
            self._cache_add(choices.copy(), result)
        return result^

    def _cache_full(self, n: Int) -> Bool:
        """Whether the cache has no room for a key of `n` choices."""
        return (
            len(self.cache) >= CACHE_SIZE
            or self.cache_choices + n > CACHE_CHOICES
        )

    def _cache_add(mut self, var key: List[ChoiceValue], result: Result):
        """Cache `result` under `key` (which has room, see `_cache_full`)."""
        if key not in self.cache:
            self.cache_choices += len(key)
        self.cache[key^] = result

    def _execute_forked(
        mut self, mut data: ConjectureData, base: Int
    ) -> Optional[String]:
        """Run the test case in a child process, logging to the shared
        memory at `base`, and rebuild it in `data` from the log. None if
        the child couldn't be started."""
        data.fork_log = ForkLog(base, LOG_SIZE)
        var pid = fork_process()
        if pid == 0:
            prepare_child(self.settings.timeout, quiet=not data.is_final)
            var msg = self._execute_here(data)
            data.log_end(msg)
            exit_child(0)
        data.fork_log = None
        if pid < 0:
            return None
        var status = wait_process(pid)
        var reader = LogReader(base)
        try:
            var finished = data.load_fork_log(reader)
            if finished:
                return finished.value()
        except e:
            # what the child sent back is inconsistent: it overwrote its
            # own memory (e.g. a use after free or a double free)
            data.status = Status.INTERESTING
            data.interesting_origin = "Crash: corrupted memory"
            return String(
                "Crash: the test case corrupted its memory (the record of",
                " it sent back by the child process has ",
                e,
                "), in a child process (Settings(fork=True))",
            )
        if reader.overflowed:
            # more than LOG_SIZE bytes of choices and notes
            data.status = Status.OVERRUN
            return String()
        data.status = Status.INTERESTING
        var sig = term_signal(status)
        if sig == SIGALRM and self.settings.timeout:
            data.interesting_origin = "Timeout"
            return String(
                "Timeout: the test case ran longer than ",
                self.settings.timeout.value(),
                " ms (Settings(timeout=...))",
            )
        if sig != 0:
            var name = signal_name(sig)
            data.interesting_origin = String("Crash: ", name)
            return String(
                "Crash: the test case was killed by ",
                name,
                " (signal ",
                sig,
                "), in a child process (Settings(fork=True))",
            )
        var code = exit_code(status) if exited(status) else -1
        data.interesting_origin = String("Crash: exit ", code)
        return String(
            "Crash: the test case exited with status ",
            code,
            " before finishing, in a child process (Settings(fork=True));",
            " a sanitizer's report, if there was one, is printed above",
        )

    def _execute_here(mut self, mut data: ConjectureData) -> String:
        """`execute`, in this process."""
        var error_msg = String()
        var was_running = 0  # a test case that runs a test of its own
        if self.crash_flag != 0:
            was_running = _Flag(unsafe_from_address=self.crash_flag)[]
            _Flag(unsafe_from_address=self.crash_flag)[] = 1
        try:
            self.test_fn(data)
        except e:
            if data.frozen and is_stop_test(e):
                pass
            elif is_unsatisfied_assumption(e):
                data.status = Status.INVALID
            elif is_stop_test(e):
                # a StopTest from a draw after the test caught it: keep status
                pass
            else:
                error_msg = String(e)
                if data.failure_signature.byte_length() > 0:
                    error_msg = signed_message(
                        data.failure_signature, error_msg, replace=False
                    )
                data.status = Status.INTERESTING
                data.interesting_origin = interesting_origin(error_msg)
        if self.crash_flag != 0:
            _Flag(unsafe_from_address=self.crash_flag)[] = was_running
        data.freeze()
        return error_msg^

    def test_function(mut self, mut data: ConjectureData) -> Result:
        """Run `data` through the test and record the outcome."""
        var msg = self.execute(data)
        self.last_error = msg
        var result = Result(data.as_result())
        if self.settings.verbosity >= Verbosity.debug:
            var line = String("  ", result[].status, " [")
            for k in range(len(result[].nodes)):
                if k > 0:
                    line += ", "
                line += String(result[].nodes[k].value)
            line += "]"
            print(line)
        self._record(result, msg)
        return result^

    def _record(mut self, result: Result, msg: String):
        ref r = result[]
        if r.misaligned:
            self.misaligned_count += 1
        var flaky = self.tree.record(r.nodes, r.status, r.interesting_origin)
        if flaky.byte_length() > 0 and self.flaky_strategy.byte_length() == 0:
            self.flaky_strategy = flaky
        if self.tree.conflict:
            if self.flaky_replay.byte_length() == 0:
                self.flaky_replay = self._describe_conflict(
                    self.tree.conflict.value(), msg
                )
            self.tree.conflict = None
        if not self.health_check_done:
            self.health_draw_ns += r.draw_time_ns
            if r.status == Status.OVERRUN and not r.hit_max_choices:
                self.health_overruns += 1
        var key = r.choices()
        if key in self.cache:
            self.duplicate_count += 1
            self.consecutive_duplicates += 1
        else:
            self.consecutive_duplicates = 0
        if self._cache_full(len(key)):
            self.cache = Dict[List[ChoiceValue], Result]()
            self.cache_choices = 0
        self._cache_add(key^, result)
        if self.collecting_stats:
            try:
                self.stats.record(r)
            except:
                pass
        for c in r.comparisons:
            self.constants[].learn(c.rhs)
        if r.status == Status.VALID:
            self.valid_count += 1
        elif r.status == Status.INVALID:
            self.invalid_count += 1
            for e in r.events:
                if e.startswith(_INVALID_PREFIX):
                    var why = String(e.removeprefix(_INVALID_PREFIX))
                    self.invalid_reasons[why] = (
                        self.invalid_reasons.get(why, 0) + 1
                    )
        elif r.status == Status.OVERRUN:
            self.overrun_count += 1
        if r.status >= Status.VALID:
            for item in r.target_observations.items():
                var label = item.key
                var score = item.value
                try:
                    if label not in self.best_targets:
                        self.best_targets[label] = result
                    else:
                        ref best = self.best_targets[label][]
                        var best_score = best.target_observations[label]
                        if score > best_score or (
                            score == best_score
                            and sort_key_less(r.nodes, best.nodes)
                        ):
                            self.best_targets[label] = result
                except:
                    pass
        if len(r.target_observations) > 0 and self.front:
            if self.front.value().add(result):
                self.db.value().save(self.pareto_key(), r.choices())
            self.sync_front()
        if r.status == Status.INTERESTING:
            var origin = r.interesting_origin
            if origin not in self.interesting:
                if self.stop_addr != 0:
                    _Flag(unsafe_from_address=self.stop_addr)[] = 1
                self.origins.append(origin)
                self.last_bug_found_at = self.call_count
                if self.first_bug_found_at < 0:
                    self.first_bug_found_at = self.call_count
                    self.first_bug_found_ns = perf_counter_ns()
                self.interesting[origin] = result
                self.interesting_errors[origin] = msg
                self.save_choices(r.choices())
            else:
                try:
                    ref existing = self.interesting[origin][]
                    if sort_key_less(r.nodes, existing.nodes):
                        self.interesting[origin] = result
                        self.interesting_errors[origin] = msg
                        self.save_choices(r.choices())
                except:
                    pass

    def is_cached(self, choices: List[ChoiceValue]) -> Bool:
        """Whether `cached_test_function(choices)` wouldn't run the test."""
        if choices in self.cache:
            return True
        var used = self.tree.simulate(choices)
        return Bool(used) and used.value() in self.cache

    def cached_test_function(
        mut self,
        choices: List[ChoiceValue],
        *,
        extend: Int = 0,
        extend_simplest: Bool = False,
    ) -> Result:
        """Run the test on exactly `choices` (cached). With `extend > 0`, up
        to that many extra random choices may be drawn past the end; with
        `extend < 0`, any number. `extend_simplest` extends with the simplest
        choices instead of random ones."""
        if extend == 0 and not extend_simplest:
            try:
                if choices in self.cache:
                    return self.cache[choices]
                var used = self.tree.simulate(choices)
                if used and used.value() in self.cache:
                    return self.cache[used.value()]
            except:
                pass
        var max_choices = -1
        if not extend_simplest:
            if extend >= 0:
                max_choices = len(choices) + extend
        var data = self.new_data(
            choices.copy(),
            max_choices=max_choices,
            extend_simplest=extend_simplest,
        )
        var result = self.test_function(data)
        if extend == 0 and not extend_simplest:
            if not self._cache_full(len(choices)):
                self._cache_add(choices.copy(), result)
        return result^

    def pareto_key(self) -> String:
        return self.db_key + ".pareto"

    def shrunk_key(self) -> String:
        """The key of the saved failures that a run shrank (and reported),
        unlike those saved before shrinking or by `fuzz_one_input`."""
        return self.db_key + ".shrunk"

    def save_shrunk(mut self, choices: List[ChoiceValue]):
        """Save a shrunk failure, marked as shrunk."""
        if self.db and self.db_key.byte_length() > 0:
            self.db.value().save(self.db_key, choices)
            self.db.value().save(self.shrunk_key(), choices)

    def sync_front(mut self):
        """Delete members evicted from the Pareto front from the database."""
        if not self.front:
            return
        var evicted = self.front.value().evicted.copy()
        self.front.value().evicted = List[List[ChoiceValue]]()
        if self.db:
            for c in evicted:
                self.db.value().delete(self.pareto_key(), c)

    def save_choices(mut self, choices: List[ChoiceValue]):
        if self.db and self.db_key.byte_length() > 0:
            self.db.value().save(self.db_key, choices)
            self.saved.append(choices.copy())

    def prune_saved(mut self, keep: List[List[ChoiceValue]]):
        """Delete the examples saved during this run except those in `keep`
        (the final shrunk failures), so the database holds one example per
        bug."""
        var saved = self.saved.copy()
        for c in saved:
            var kept = False
            for k in keep:
                if k == c:
                    kept = True
                    break
            if not kept:
                self.delete_choices(c)
        self.saved = List[List[ChoiceValue]]()

    def delete_choices(mut self, choices: List[ChoiceValue]):
        if self.db and self.db_key.byte_length() > 0:
            self.db.value().delete(self.db_key, choices)
            self.db.value().delete(self.shrunk_key(), choices)

    # ===------------------------------------------------------------------=== #
    # Phases
    # ===------------------------------------------------------------------=== #

    def reuse_existing_examples(mut self):
        """Replay saved failures; drop those that no longer fail."""
        if not self.settings.phases.reuse or not self.db:
            return
        if self.db_key.byte_length() == 0:
            return
        var saved = self.db.value().fetch(self.db_key)
        # simplest first (shortlex on the serialized form is a fine proxy)
        for i in range(1, len(saved)):
            var j = i
            while j > 0 and len(saved[j]) < len(saved[j - 1]):
                saved.swap_elements(j, j - 1)
                j -= 1
        var shrunk = self.db.value().fetch(self.shrunk_key())
        for choices in shrunk:
            if choices not in saved:
                self.db.value().delete(self.shrunk_key(), choices)
        var all_exact = True
        for choices in saved:
            var result = self.cached_test_function(choices)
            if result[].status != Status.INTERESTING:
                self.delete_choices(choices)
            else:
                # prunable once a simpler example for its bug is known
                self.saved.append(choices.copy())
                # only a failure that an earlier run shrank, and that
                # replays exactly (not using fewer choices, or having one
                # clamped), is shrunk already
                if result[].choices() != choices or choices not in shrunk:
                    all_exact = False
        if len(self.interesting) > 0:
            self.reused_exact = all_exact
            self.debug(
                String(
                    "Reused ",
                    len(self.interesting),
                    " failing example(s)",
                    " exactly" if all_exact else "",
                )
            )
            return
        # Seed targeting with the Pareto front saved by earlier runs.
        var desired = max(2, (self.settings.max_examples + 9) // 10)
        if self.front and len(saved) < desired:
            var pareto = self.db.value().fetch(self.pareto_key())
            for i in range(1, len(pareto)):
                var j = i
                while j > 0 and len(pareto[j]) < len(pareto[j - 1]):
                    pareto.swap_elements(j, j - 1)
                    j -= 1
            var n = 0
            for choices in pareto:
                if n >= desired - len(saved):
                    break
                n += 1
                var result = self.cached_test_function(choices)
                if not self.front.value().contains(result):
                    self.db.value().delete(self.pareto_key(), choices)
                if result[].status == Status.INTERESTING:
                    break

    def _stopped(mut self) -> Bool:
        """Whether this worker should stop because another found a
        failure (and this one hasn't). With `report_multiple_bugs`, it
        looks for other bugs for a while first, as a run does after its
        own first failure (`should_generate_more`): until it has made as
        many calls again as when it saw the flag."""
        if (
            self.stop_addr == 0
            or len(self.interesting) > 0
            or _Flag(unsafe_from_address=self.stop_addr)[] == 0
        ):
            return False
        if (
            not self.settings.phases.shrink
            or not self.settings.report_multiple_bugs
        ):
            return True
        if self.stop_seen_at < 0:
            self.stop_seen_at = self.call_count
        return self.call_count >= max(
            MIN_TEST_CALLS,
            min(self.stop_seen_at + 1000, self.stop_seen_at * 2),
        )

    def too_many_invalid(self) -> Bool:
        """Whether it's 99% certain that under 1% of test cases are valid
        (see `INVALID_THRESHOLD_BASE`)."""
        return (
            self.invalid_count + self.overrun_count
            > INVALID_THRESHOLD_BASE + INVALID_PER_VALID * self.valid_count
        )

    def should_generate_more(mut self) -> Bool:
        if self._stopped():
            return False
        if (
            self.valid_count >= self.settings.max_examples
            and not self._coverage_wants_more()
        ):
            return False
        if self.tree.is_exhausted():
            return False
        if self.too_many_invalid():
            return False
        if self.consecutive_duplicates > max(
            100, 2 * self.settings.max_examples
        ):
            return False
        if len(self.interesting) == 0:
            return True
        if (
            not self.settings.phases.shrink
            or not self.settings.report_multiple_bugs
        ):
            return False
        # keep looking for other bugs for a while after the first one, but
        # not more than 10 seconds
        if (
            self.first_bug_found_ns >= 0
            and perf_counter_ns() - self.first_bug_found_ns
            > MORE_BUGS_SECONDS * 1_000_000_000
        ):
            return False
        return self.call_count < MIN_TEST_CALLS or self.call_count < min(
            self.first_bug_found_at + 1000, self.last_bug_found_at * 2
        )

    def _top_invalid_reasons(self) -> String:
        """The most common reasons test cases were rejected, for the
        `filter_too_much` message."""
        var keys = List[String]()
        for item in self.invalid_reasons.items():
            var j = len(keys)
            try:
                while j > 0 and self.invalid_reasons[keys[j - 1]] < item.value:
                    j -= 1
            except:
                pass
            keys.insert(j, item.key)
        if len(keys) == 0:
            return String()
        var out = String(" Most rejections were by:")
        for k in range(min(3, len(keys))):
            out += String(
                " ",
                keys[k],
                " (",
                self.invalid_reasons.get(keys[k], 0),
                ")",
                ";" if k + 1 < min(3, len(keys)) else ".",
            )
        return out^

    def _coverage_wants_more(mut self) -> Bool:
        """With `check_coverage`, whether the coverage requirements are
        still undecided, so generation should go on past `max_examples`.
        Checked at doubling numbers of examples, as QuickCheck does."""
        if (
            not self.settings.check_coverage
            or len(self.stats.cover_order) == 0
            or self.coverage_verdict != COVERAGE_UNDECIDED
            or len(self.interesting) > 0
        ):
            return False
        if self.stats.valid < self.coverage_next_check:
            return True
        try:
            var v = self.stats.coverage_verdict(
                self.settings.check_coverage.value()
            )
            if v != COVERAGE_UNDECIDED:
                self.coverage_verdict = v
                return False
        except:
            return False
        self.coverage_next_check *= 2
        return self.stats.valid < COVERAGE_MAX_EXAMPLES

    def _health_check(mut self) raises:
        """Fail early if the strategy mostly produces invalid data."""
        if self.health_check_done:
            return
        if self.valid_count >= 10 or len(self.interesting) > 0:
            self.health_check_done = True
            return
        if self.invalid_count >= 50 and not self.settings.suppressed(
            HealthCheck.filter_too_much
        ):
            raise Error(
                String(
                    "FailedHealthCheck: It looks like this test is filtering",
                    " out a lot of inputs. ",
                    self.valid_count,
                    " inputs were generated successfully, while ",
                    self.invalid_count,
                    " inputs were filtered out. Try to construct values that",
                    " satisfy the conditions directly instead of using",
                    " filter() or assume().",
                    self._top_invalid_reasons(),
                    " (suppress with HealthCheck.filter_too_much)",
                )
            )
        if self.health_overruns >= 20 and not self.settings.suppressed(
            HealthCheck.data_too_large
        ):
            raise Error(
                String(
                    "FailedHealthCheck: The test cases being generated are",
                    " too large: ",
                    self.health_overruns,
                    " of them exceeded the maximum size. Try decreasing the",
                    " size of the data being generated (e.g. with max_size),",
                    " or raise Settings.max_test_case_size (",
                    self.settings.max_length(),
                    ").",
                    " (suppress with HealthCheck.data_too_large)",
                )
            )
        var deadline = self.settings.deadline_ns()
        var limit = max(
            1_000_000_000, 5 * (deadline if deadline > 0 else 6_000_000_000)
        )
        if self.health_draw_ns > limit and not self.settings.suppressed(
            HealthCheck.too_slow
        ):
            raise Error(
                String(
                    "FailedHealthCheck: Input generation is slow: only ",
                    self.valid_count,
                    " valid inputs after ",
                    Float64(self.health_draw_ns) / 1e9,
                    " seconds of drawing data. Try generating smaller or",
                    " simpler data. (suppress with HealthCheck.too_slow)",
                )
            )

    def generate_new_examples(mut self) raises:
        if not self.settings.phases.generate:
            return
        if len(self.interesting) > 0:
            return
        # The simplest possible example first.
        var zero = self.cached_test_function(
            List[ChoiceValue](), extend_simplest=True
        )
        if (
            zero[].status == Status.OVERRUN
            or (
                zero[].status == Status.VALID
                and zero[].length > self.settings.max_length() // 2
            )
        ) and not self.settings.suppressed(HealthCheck.large_base_example):
            raise Error(
                "FailedHealthCheck: The smallest natural input for this test"
                " is very large. This makes it difficult to generate good"
                " inputs and to shrink failing ones. If the test needs inputs"
                " this large, raise Settings.max_test_case_size. (suppress"
                " with HealthCheck.large_base_example)"
            )
        # Hypothesis's "small examples first": early test cases are limited
        # to a few times the size of the simplest completion of their prefix,
        # so simple bugs are found with simple inputs.
        var small_cap = min(self.settings.max_examples // 10, 50)
        # Targeting: with a small budget, one pass halfway through, which
        # runs to the end of the budget; with a large one, passes that start
        # early and alternate with generation (see `_should_optimize_now`).
        if self.settings.max_examples < 1000:
            self.next_optimize_at = max(
                self.settings.max_examples // 2, small_cap + 1, 10
            )
        else:
            self.next_optimize_at = max(200, small_cap + 1)
        var consecutive_zero_extend_invalid = 0
        self.collecting_stats = True
        while self.should_generate_more():
            self.check_flaky()
            self._health_check()
            var prefix = self.tree.generate_novel_prefix(self.tree_provider)
            var max_choices = -1
            if (
                self.valid_count <= small_cap
                and self.call_count <= 5 * small_cap
                and len(self.interesting) == 0
                and consecutive_zero_extend_invalid < 5
            ):
                var minimal = self.cached_test_function(
                    prefix, extend_simplest=True
                )
                if minimal[].status < Status.VALID:
                    consecutive_zero_extend_invalid += 1
                    continue
                consecutive_zero_extend_invalid = 0
                var extension = len(minimal[].nodes) - len(prefix)
                max_choices = len(prefix) + max(extension, 1) * 5
                # Choose the random continuation now, through the tree, and
                # skip it if it only leads to known test cases (Hypothesis's
                # `simulate_test_function` check).
                var trial = self.tree.extend_randomly(
                    prefix, self.tree_provider, max_choices
                )
                if not trial:
                    continue
                prefix = trial.value().copy()
            var data = self.new_data(prefix^, max_choices=max_choices)
            var result = self.test_function(data)
            self._health_check()
            self.generate_mutations_from(result)
            if len(self.interesting) == 0 and self._should_optimize_now():
                # hill climbing would skew the statistics
                self.collecting_stats = False
                self._run_optimize_pass()
                self.collecting_stats = True
        self.collecting_stats = False
        if self.tree.is_exhausted() or self.consecutive_duplicates > max(
            100, 2 * self.settings.max_examples
        ):
            self.exit_reason = "exhausted the search space"
        elif (
            self.valid_count > self.settings.max_examples
            and self.settings.check_coverage
        ):
            # generation went on past max_examples (`_coverage_wants_more`)
            if self.coverage_verdict != COVERAGE_UNDECIDED:
                self.exit_reason = "check_coverage reached a verdict"
            else:
                self.exit_reason = String(
                    "check_coverage was still undecided after ",
                    COVERAGE_MAX_EXAMPLES,
                    " examples",
                )
        elif self.valid_count >= self.settings.max_examples:
            self.exit_reason = "max_examples"
        elif self.too_many_invalid():
            self.exit_reason = String(
                "max_examples=",
                self.settings.max_examples,
                ", but < 1% of test cases satisfied assumptions",
            )

    def generate_mutations_from(mut self, var result: Result):
        """Try copying the choices of one span over another span with the
        same label (port of `generate_mutations_from`)."""
        if result[].status < Status.INVALID:
            return
        var initial_calls = self.call_count
        var failed = 0
        while (
            self.should_generate_more()
            and self.call_count <= initial_calls + 5
            and failed <= 5
        ):
            ref spans = result[].spans
            # group spans by label
            var groups = Dict[UInt64, List[Int]]()
            for i in range(len(spans)):
                var lbl = spans[i].label
                try:
                    if lbl in groups:
                        groups[lbl].append(i)
                    else:
                        var l = List[Int]()
                        l.append(i)
                        groups[lbl] = l^
                except:
                    pass
            var candidates = List[List[Int]]()
            for g in groups.values():
                if len(g) >= 2:
                    candidates.append(g.copy())
            if len(candidates) == 0:
                return
            ref group = candidates[
                Int(self.random.below(UInt64(len(candidates))))
            ]
            var a = Int(self.random.below(UInt64(len(group))))
            var b = Int(self.random.below(UInt64(len(group) - 1)))
            if b >= a:
                b += 1
            var s1 = spans[group[a]].copy()
            var s2 = spans[group[b]].copy()
            if s1.start > s2.start:
                var t = s1.copy()
                s1 = s2.copy()
                s2 = t^
            var choices = result[].choices()
            var attempt = List[ChoiceValue]()
            if s1.start <= s2.start and s2.end <= s1.end:
                # nested: replace the outer span with the inner one
                for k in range(s2.start):
                    attempt.append(choices[k].copy())
                for k in range(s1.start, len(choices)):
                    attempt.append(choices[k].copy())
            else:
                var use_first = self.random.getrandbits(1) == 0
                var rs = s1.start if use_first else s2.start
                var re = s1.end if use_first else s2.end
                for k in range(s1.start):
                    attempt.append(choices[k].copy())
                for k in range(rs, re):
                    attempt.append(choices[k].copy())
                for k in range(s1.end, s2.start):
                    attempt.append(choices[k].copy())
                for k in range(rs, re):
                    attempt.append(choices[k].copy())
                for k in range(s2.end, len(choices)):
                    attempt.append(choices[k].copy())
            var new = self.cached_test_function(attempt)
            if new[].status == Status.OVERRUN:
                failed += 1
                continue
            if new[].status >= result[].status and new[].choices() != choices:
                result = new
                failed = 0
            else:
                failed += 1

    def _should_optimize_now(self) -> Bool:
        """Whether to run a targeting pass now (Hypothesis's
        `_should_optimise_now`)."""
        if not self.settings.phases.target:
            return False
        if self.valid_count >= self.next_optimize_at:
            return True
        # after the first pass, with a large budget left, run another as
        # soon as generation beats a score
        if (
            not self.scores_at_last_pass
            or self.settings.max_examples < 1000
            or self.target_valid_spent >= self.settings.max_examples // 2
        ):
            return False
        ref last = self.scores_at_last_pass.value()
        for item in self.best_targets.items():
            var score = self._score(item.value, item.key)
            if score and score.value() > last.get(item.key, neg_inf()):
                return True
        return False

    def _run_optimize_pass(mut self) raises:
        """Run one targeting pass, then schedule the next (Hypothesis's
        `_run_optimise_pass`): half of `max_examples` at most goes to
        targeting."""
        var max_valid = -1
        if self.settings.max_examples >= 1000:
            var remaining = (
                self.settings.max_examples // 2 - self.target_valid_spent
            )
            max_valid = self.valid_count + min(
                max(200, remaining // 4), remaining
            )
        var start_valid = self.valid_count
        var improved = False
        try:
            improved = self.optimize_targets(max_valid=max_valid)
        finally:
            var spent = self.valid_count - start_valid
            self.target_valid_spent += spent
            # alternate with generation, for as long as passes improve and
            # the budget lasts
            if (
                max_valid >= 0
                and improved
                and self.target_valid_spent < self.settings.max_examples // 2
            ):
                self.next_optimize_at = self.valid_count + spent
            else:
                self.next_optimize_at = Int.max
            var scores = Dict[String, Float64]()
            for item in self.best_targets.items():
                var score = self._score(item.value, item.key)
                if score:
                    scores[item.key] = score.value()
            self.scores_at_last_pass = scores^

    def _targeting_done(mut self) -> Bool:
        """Whether the current targeting pass must stop: Hypothesis stops it
        when the run ends (`test_function`'s limits)."""
        if len(self.interesting) > 0 or not self.should_generate_more():
            return True
        return (
            self.target_max_valid >= 0
            and self.valid_count >= self.target_max_valid
        )

    def optimize_targets(mut self, max_valid: Int = -1) raises -> Bool:
        """Hill-climb each target's best test case, with more improvements
        allowed each round, until a round improves nothing and makes no
        test calls (Hypothesis's `optimise_targets`). Stops early at
        `max_valid` valid test cases, if it isn't -1. Returns whether
        anything improved. The Pareto front is optimized afterwards, in
        `proptest.core`."""
        self.target_max_valid = max_valid
        var improved = False
        var max_improvements = 10
        while True:
            var prev_calls = self.call_count
            var any_improvements = False
            var labels = List[String]()
            for k in self.best_targets.keys():
                labels.append(k)
            for label in labels:
                if self._targeting_done():
                    return improved
                var start = self.best_targets.get(label)
                if not start:
                    continue
                if self._hill_climb(label, start.value(), max_improvements) > 0:
                    any_improvements = True
                    improved = True
            if len(self.interesting) > 0:
                break
            max_improvements *= 2
            if any_improvements:
                continue
            if prev_calls == self.call_count:
                break
        return improved

    def _hill_climb(
        mut self, label: String, var current: Result, max_improvements: Int
    ) raises -> Int:
        """Raise `label`'s score from `current` (port of
        `Optimiser.hill_climb`): from the last choice back, find how far
        each integer, float, boolean or bytes choice can move up, then
        down, while the score doesn't fall. Moves that keep the score are
        taken if the test case doesn't grow. Starts again from the end after
        each change, skipping choices already tried. Returns the number of
        improvements."""
        var improvements = 0
        var examined = Set[Int]()
        var prev_id = -1
        var i = len(current[].nodes) - 1
        while i >= 0 and improvements <= max_improvements:
            if self._targeting_done():
                break
            if current[].id != prev_id:
                i = len(current[].nodes) - 1
                prev_id = current[].id
            if i in examined:
                i -= 1
                continue
            examined.add(i)
            var kind = current[].nodes[i].value.kind
            if kind != INTEGER and kind != FLOAT and kind != BOOLEAN:
                # bytes as a big-endian number, which Int128 holds
                if kind != BYTES or len(current[].nodes[i].value.seq) > 15:
                    continue
            var at = i

            def up(
                k: Int,
            ) raises {
                mut self, mut current, mut improvements, at, label
            } -> Bool:
                return self._attempt_replace(
                    label, current, improvements, at, k
                )

            def down(
                k: Int,
            ) raises {
                mut self, mut current, mut improvements, at, label
            } -> Bool:
                return self._attempt_replace(
                    label, current, improvements, at, -k
                )

            # whether the score rises or falls with the choice is unknown
            _ = find_integer(up)
            _ = find_integer(down)
        return improvements

    def _run_extended(mut self, choices: List[ChoiceValue]) -> Result:
        """`cached_test_function(choices, extend=-1)`, but reusing the result
        when `choices` already decide how the test case ends, and caching
        the result under the choices it made (as Hypothesis's cache does
        for every extended call). Without this, retrying a move the climber
        made before costs a test call and restarts the climb."""
        try:
            if choices in self.cache:
                var cached = self.cache[choices]
                if cached[].status != Status.OVERRUN:
                    return cached^
            var used = self.tree.simulate(choices)
            if used and used.value() in self.cache:
                return self.cache[used.value()]
        except:
            pass
        var result = self.cached_test_function(choices, extend=-1)
        if result[].status != Status.OVERRUN:
            var made = result[].choices()
            if made not in self.cache and not self._cache_full(len(made)):
                self._cache_add(made^, result)
        return result^

    def _consider_for_target(
        self,
        r: Result,
        label: String,
        mut current: Result,
        mut improvements: Int,
    ) -> Bool:
        """Take `r` as the climb's current test case if its score is higher,
        or the same without more choices (`Optimiser.consider_new_data`)."""
        if r[].status < Status.VALID:
            return False
        var s = self._score(r, label)
        var c = self._score(current, label)
        var score = s.value() if s else neg_inf()
        var now = c.value() if c else neg_inf()
        if score < now:
            return False
        if score > now:
            improvements += 1
            current = r
            return True
        if len(r[].nodes) <= len(current[].nodes):
            current = r
            return True
        return False

    def _attempt_replace(
        mut self,
        label: String,
        mut current: Result,
        mut improvements: Int,
        i: Int,
        k: Int,
    ) -> Bool:
        """Try choice `i` of the current test case "k larger"
        (`Optimiser.hill_climb.attempt_replace`)."""
        # don't drive an unbounded score up forever
        if abs(k) > (1 << 20) or i >= len(current[].nodes):
            return False
        if self._targeting_done():
            return False
        ref node = current[].nodes[i]
        if node.was_forced:
            return False
        var v = node.value.copy()
        if v.kind == INTEGER:
            v.i += Int128(k)
        elif v.kind == FLOAT:
            v.f += Float64(k)
        elif v.kind == BOOLEAN:
            if abs(k) > 1:
                return False
            v.i = 1 if k == 1 else 0
        elif v.kind == BYTES:
            var n = Int128(0)
            for b in v.seq:
                n = n * 256 + Int128(b)
            n += Int128(k)
            # not below zero, and not shorter (b"01" stays two bytes)
            if n < 0:
                return False
            var digits = List[UInt32]()
            while n > 0:
                digits.append(UInt32(n % 256))
                n //= 256
            if len(digits) > 16:
                return False
            var seq = List[UInt32]()
            for _ in range(len(v.seq) - len(digits)):
                seq.append(0)
            for j in range(len(digits)):
                seq.append(digits[len(digits) - 1 - j])
            v.seq = seq^
        else:
            return False
        if not choice_permitted(v, node.constraints):
            return False
        for _ in range(3):
            var choices = current[].choices()
            var attempt_choices = choices.copy()
            attempt_choices[i] = v.copy()
            var attempt = self._run_extended(attempt_choices)
            if self._consider_for_target(attempt, label, current, improvements):
                return True
            if attempt[].status == Status.OVERRUN:
                return False
            if len(attempt[].nodes) == len(current[].nodes):
                return False
            # the change altered the size of a span around the choice: try
            # the new span's choices in place of the old one's
            var spans = current[].spans.copy()
            var new_spans = attempt[].spans.copy()
            var new_choices = attempt[].choices()
            for j in range(len(spans)):
                if spans[j].start >= i + 1:
                    break
                if spans[j].end <= i or j >= len(new_spans):
                    continue
                if spans[j].choice_count() == new_spans[j].choice_count():
                    continue
                var spliced = List[ChoiceValue]()
                for c in range(i):
                    spliced.append(choices[c].copy())
                for c in range(new_spans[j].start, new_spans[j].end):
                    spliced.append(new_choices[c].copy())
                for c in range(spans[j].end, len(choices)):
                    spliced.append(choices[c].copy())
                if self._consider_for_target(
                    self.cached_test_function(spliced),
                    label,
                    current,
                    improvements,
                ):
                    return True
        return False

    def _score(self, r: Result, label: String) -> Optional[Float64]:
        try:
            if label in r[].target_observations:
                return r[].target_observations[label]
        except:
            pass
        return None

    def _describe_conflict(self, c: ReplayConflict, msg: String) -> String:
        var out = String(
            "Flaky: Inconsistent results from replaying a test case!",
            c,
            (
                "\nThe test ran twice on the same choices and ended"
                " differently, so it may depend on state outside its"
                " inputs, such as a captured mutable variable or the clock."
            ),
        )
        if c.last == Status.INTERESTING:
            var earlier = self.interesting_errors.get(c.last_origin, String())
            if earlier.byte_length() > 0:
                out += String("\nThe earlier error: ", earlier)
        if c.this == Status.INTERESTING:
            out += String("\nThe later error: ", msg)
        return out^

    def check_flaky(self) raises:
        """Raise if data generation or the test was found to be
        non-deterministic."""
        if self.flaky_strategy.byte_length() > 0:
            raise Error(
                String(
                    (
                        "FlakyStrategyDefinition: Inconsistent data generation!"
                        " Data generation behaved differently between different"
                        " runs ("
                    ),
                    self.flaky_strategy,
                    (
                        "). Is the strategy or test depending on external"
                        " state, such as a captured mutable variable or the"
                        " clock?"
                    ),
                )
            )
        if self.flaky_replay.byte_length() > 0:
            raise Error(self.flaky_replay)

    def _generate_and_target(mut self) raises:
        """The generate and target phases."""
        self.generate_new_examples()
        # targeting normally runs within generation; on its own only when
        # generation is off (as in Hypothesis)
        if (
            not self.settings.phases.generate
            and self.settings.phases.target
            and len(self.best_targets) > 0
            and len(self.interesting) == 0
        ):
            _ = self.optimize_targets()

    def _use_workers(self) -> Bool:
        return (
            self.settings.worker_count() > 1
            and self.settings.max_examples > 1
            and self.settings.phases.generate
            and not self.settings.check_coverage
            and len(self.interesting) == 0
        )

    def _generate_in_workers(mut self) raises -> Bool:
        """Run the generate and target phases in `Settings.workers`
        forked processes, each with its own seed and a share of
        `max_examples`, then replay here the failures they found, so that
        they are shrunk here. The first worker to find a failure sets a
        flag in shared memory that makes the others stop after their
        current test case. False if the workers couldn't be started."""
        var k = min(self.settings.worker_count(), self.settings.max_examples)
        var flag = map_shared(4096)
        if flag == 0:
            return False
        var logs = List[Int]()
        for _ in range(k):
            var base = map_shared(LOG_SIZE)
            if base == 0:
                break
            logs.append(base)
        if len(logs) < k:
            for base in logs:
                unmap_shared(base, LOG_SIZE)
            unmap_shared(flag, 4096)
            return False
        var seeds = Random(self.seed ^ 0xD1B54A32D192ED03)
        var pids = List[Int]()
        for i in range(k):
            var worker_seed = seeds.next_u64()
            var share = self.settings.max_examples // k + (
                1 if i < self.settings.max_examples % k else 0
            )
            var pid = fork_process()
            if pid == 0:
                self._run_worker(worker_seed, share, flag, logs[i])
                exit_child(0)
            if pid < 0:
                # stop the workers already started, and run here instead
                _Flag(unsafe_from_address=flag)[] = 1
                break
            pids.append(pid)
        var statuses = List[Int]()
        for pid in pids:
            statuses.append(wait_process(pid))
        var started = len(pids) == k
        try:
            if started:
                self._collect_workers(logs, statuses)
        finally:
            for base in logs:
                unmap_shared(base, LOG_SIZE)
            unmap_shared(flag, 4096)
        return started

    def _run_worker(
        mut self, seed: UInt64, share: Int, flag: Int, log_base: Int
    ):
        """In a worker process: generate `share` valid test cases from
        `seed`, and write what happened to the log at `log_base`."""
        prepare_child(None, quiet=False)
        self.seed = seed
        self.random = Random(seed)
        self.tree_provider = Provider(
            Random(seed ^ 0x5DEECE66D), self.constants
        )
        self.settings.max_examples = share
        self.coverage_next_check = max(share, 100)
        self.db = None  # the parent saves the failures it replays
        self.front = None
        self.stop_addr = flag
        var error = String()
        try:
            self._generate_and_target()
            self.check_flaky()
        except e:
            error = String(e)
        var log = ForkLog(log_base, LOG_SIZE)
        log.string(error)
        for n in [
            self.call_count,
            self.valid_count,
            self.invalid_count,
            self.overrun_count,
            self.duplicate_count,
            self.misaligned_count,
        ]:
            log.int(n)
        log.string(self.exit_reason)
        log.int(len(self.origins))
        for origin in self.origins:
            try:
                log.string(origin)
                log.string(self.interesting_errors[origin])
                log.string(
                    choices_to_string(self.interesting[origin][].choices())
                )
            except:
                pass
        _write_stats(log, self.stats)
        var reasons = List[String]()
        for item in self.invalid_reasons.items():
            reasons.append(item.key)
            reasons.append(String(item.value))
        log.strings(reasons)
        log.commit()

    def _collect_workers(mut self, logs: List[Int], statuses: List[Int]) raises:
        """Add up what the workers did, and replay their failures."""
        var failures = List[Tuple[String, String]]()  # (choices, error)
        var errors = List[String]()
        var crashes = List[String]()
        for i in range(len(logs)):
            var r = LogReader(logs[i])
            if not r.more():
                var status = statuses[i]
                var sig = term_signal(status)
                crashes.append(
                    String(
                        "worker ", i, " was killed by ", signal_name(sig)
                    ) if sig
                    != 0 else String(
                        "worker ", i, " exited with status ", exit_code(status)
                    )
                )
                continue
            try:
                var error = r.string()
                if error.byte_length() > 0:
                    errors.append(error)
                self.call_count += r.int()
                self.valid_count += r.int()
                self.invalid_count += r.int()
                self.overrun_count += r.int()
                self.duplicate_count += r.int()
                self.misaligned_count += r.int()
                var reason = r.string()
                if self.exit_reason.byte_length() == 0:
                    self.exit_reason = reason
                for _ in range(r.int()):
                    _ = r.string()  # origin: the replay recomputes it
                    var msg = r.string()
                    failures.append((r.string(), msg))
                _merge_stats(self.stats, _read_stats(r))
                var reasons = r.strings()
                for j in range(0, len(reasons) - 1, 2):
                    var why = reasons[j]
                    self.invalid_reasons[why] = self.invalid_reasons.get(
                        why, 0
                    ) + Int(reasons[j + 1])
            except e:
                crashes.append(String("worker ", i, " sent back ", e))
        if self.valid_count >= self.settings.max_examples:
            self.exit_reason = "max_examples"
        # replay the failures here, simplest first per origin (`_record`)
        for f in failures:
            var choices = choices_from_string(f[0])
            var result = self.cached_test_function(choices)
            if result[].status != Status.INTERESTING:
                raise Error(
                    String(
                        "Flaky: a failure found by a worker process",
                        " (Settings(workers=...)) did not fail when",
                        " replayed (the test may depend on state outside its",
                        " inputs). Original error: ",
                        f[1],
                    )
                )
        if len(self.interesting) > 0:
            return
        if len(errors) > 0:
            raise Error(errors[0])
        if len(crashes) > 0:
            raise Error(
                String(
                    "Crash: a worker process (Settings(workers=...)) died: ",
                    ", ".join(crashes),
                    ". Use Settings(fork=True) to find and shrink the test",
                    " case that crashed.",
                )
            )

    def run(mut self) raises:
        """Run the reuse, generate and target phases. Shrinking is done by
        the caller (see `proptest.core`), which owns the shrinker."""
        self.reuse_existing_examples()
        if self.reused_exact:
            # Hypothesis's fast path for development: the failures were
            # shrunk before, and shrinking again is unlikely to help
            self.exit_reason = "reused shrunk failures from the database"
        elif not (self._use_workers() and self._generate_in_workers()):
            self._generate_and_target()
        self.check_flaky()
        if len(self.interesting) == 0 and self.valid_count == 0:
            if self.settings.max_examples > 0 and self.settings.phases.generate:
                raise Error(self.unsatisfiable_message())

    def unsatisfiable_message(self) -> String:
        """The error for a run in which no test case was valid."""
        return String(
            "Unsatisfiable: Unable to satisfy assumptions of the test. ",
            self.invalid_count,
            " examples were invalid and ",
            self.overrun_count,
            " overran.",
        )

    def all_rejected(self) -> Bool:
        """Whether test cases ran, and none was valid or failed: a run of
        the runner kit or the fuzz loop, ending so, raises
        `Unsatisfiable` rather than passing."""
        return (
            self.call_count > 0
            and self.valid_count == 0
            and len(self.interesting) == 0
        )


comptime _Flag = Pointer[Int, MutUntrackedOrigin]


def _write_stats(mut log: ForkLog, s: Statistics):
    """Write `s` to a worker's log (see `_read_stats`)."""
    for n in [s.cases, s.valid, s.invalid, s.overrun]:
        log.int(n)
    log.int(len(s.event_order))
    for e in s.event_order:
        log.string(e)
        log.int(s.events.get(e, 0))
    log.int(len(s.table_order))
    for name in s.table_order:
        log.string(name)
        try:
            ref t = s.tables[name]
            log.int(len(t))
            for item in t.items():
                log.string(item.key)
                log.int(item.value)
        except:
            log.int(0)
    log.int(len(s.measure_order))
    for name in s.measure_order:
        log.string(name)
        try:
            ref m = s.measures[name]
            log.int(m.count)
            log.int(m.nan)
            log.f64(m.sum)
            log.f64(m.min)
            log.f64(m.max)
            log.int(len(m.samples))
            for x in m.samples:
                log.f64(x)
        except:
            for _ in range(2):
                log.int(0)
            for _ in range(3):
                log.f64(0.0)
            log.int(0)
    log.int(len(s.cover_order))
    for label in s.cover_order:
        log.string(label)
        log.f64(s.cover_required.get(label, 0.0))
        log.int(s.cover_hits.get(label, 0))


def _read_stats(mut r: LogReader) raises -> Statistics:
    var s = Statistics()
    s.cases = r.int()
    s.valid = r.int()
    s.invalid = r.int()
    s.overrun = r.int()
    for _ in range(r.int()):
        var e = r.string()
        s.event_order.append(e)
        s.events[e] = r.int()
    for _ in range(r.int()):
        var name = r.string()
        s.table_order.append(name)
        var t = Dict[String, Int]()
        for _ in range(r.int()):
            var key = r.string()
            t[key] = r.int()
        s.tables[name] = t^
    for _ in range(r.int()):
        var name = r.string()
        s.measure_order.append(name)
        var m = Measure()
        m.count = r.int()
        m.nan = r.int()
        m.sum = r.f64()
        m.min = r.f64()
        m.max = r.f64()
        var n = r.int()
        if n < 0 or n > MAX_MEASURE_SAMPLES:
            raise Error("a bad number of samples")
        for _ in range(n):
            m.samples.append(r.f64())
        s.measures[name] = m^
    for _ in range(r.int()):
        var label = r.string()
        s.cover_order.append(label)
        s.cover_required[label] = r.f64()
        s.cover_hits[label] = r.int()
    return s^


def _merge_stats(mut into: Statistics, s: Statistics) raises:
    """Add a worker's statistics to `into`."""
    into.cases += s.cases
    into.valid += s.valid
    into.invalid += s.invalid
    into.overrun += s.overrun
    for e in s.event_order:
        if e not in into.events:
            into.events[e] = 0
            into.event_order.append(e)
        into.events[e] += s.events[e]
    for name in s.table_order:
        if name not in into.tables:
            into.tables[name] = Dict[String, Int]()
            into.table_order.append(name)
        ref t = into.tables[name]
        for item in s.tables[name].items():
            t[item.key] = t.get(item.key, 0) + item.value
    for name in s.measure_order:
        if name not in into.measures:
            into.measures[name] = Measure()
            into.measure_order.append(name)
        into.measures[name].merge(s.measures[name])
    for label in s.cover_order:
        if label not in into.cover_required:
            into.cover_required[label] = s.cover_required[label]
            into.cover_hits[label] = 0
            into.cover_order.append(label)
        into.cover_hits[label] += s.cover_hits[label]
