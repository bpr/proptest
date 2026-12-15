# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Running a property as a fuzz target: Hypothesis's `fuzz_one_input`.

`fuzz_target(strategies..., test)` takes the same arguments as `given`,
but instead of running the test it returns a `FuzzTarget`, whose
`fuzz_one_input(bytes)` runs the test once on inputs read from `bytes`:

```mojo
var target = fuzz_target(lists(integers()), prop)
for input in inputs_from_a_fuzzer:
    _ = target.fuzz_one_input(input)
```

The bytes are read as the test's choices (see
`internal/bytestring.mojo`), so a byte-level fuzzer drives the strategies.
A failure is saved to the example database before its error is re-raised,
so `given` replays and shrinks it on the next run, as long as both use the
same `Settings.database_key` (each defaults to its call site).

`target.fuzz(seconds)` is a fuzzer of its own, with no bytes involved: a
loop that keeps a corpus of choice sequences that covered something new
and mutates them, then shrinks and reports any failures as `given` does.
Hypothesis has no such loop (HypoFuzz, a separate project, is one).
`fuzz_all(t1, t2, ...)` shares a time budget among several targets, as
HypoFuzz does, favoring those still covering new features.
"""

from std.collections import Set
from std.hash import hash
from std.math import ceil, log
from std.memory.alloc import unsafe_alloc
from std.reflection import call_location, SourceLocation
from std.time import perf_counter_ns

from proptest.core import (
    _log_given,
    _note_given,
    _raise_failures,
    _resolve_settings,
    shrink_and_replay,
)
from proptest.internal.bytestring import ByteReader, encode_choices
from proptest.internal.choice import (
    ChoiceValue,
    Constraints,
    INTEGER,
    FLOAT,
    BOOLEAN,
    BYTES,
    STRING,
    choice_permitted,
    choice_simplest,
    sort_key_less,
)
from proptest.internal.data import (
    ConjectureData,
    ConjectureResult,
    Result,
    Status,
)
from proptest.internal.provider import Constants, _boundary_byte
from proptest.internal.engine import (
    ConjectureRunner,
    TestFunction,
    RunReport,
    MORE_BUGS_SECONDS,
)
from proptest.internal.floats import (
    float_nan,
    neg_inf,
    next_up,
    pos_inf,
    smallest_subnormal,
)
from proptest.internal.random import Random
from proptest.pools import CoveragePool
from proptest.runners import (
    TestCase,
    generate_case,
    mutate_case,
    run_mutation,
)
from proptest.settings import Settings, Verbosity
from proptest.strategies.strategy import Strategy, format_value


def _fuzz_one(
    mut runner: ConjectureRunner, buffer: List[UInt8]
) raises -> Optional[List[UInt8]]:
    var data = runner.new_data(List[ChoiceValue]())
    var n = min(len(buffer), runner.settings.max_length())
    data.byte_reader = ByteReader(List[UInt8](buffer[:n]))
    var msg = runner.execute(data)
    if data.status == Status.INTERESTING:
        # Save only the simplest failure seen so far for each origin, so a
        # long run makes a logarithmic number of writes (as in Hypothesis).
        var origin = data.interesting_origin
        var known = runner.interesting.get(origin)
        if not known or not sort_key_less(known.value()[].nodes, data.nodes):
            if runner.db and runner.db_key.byte_length() > 0:
                runner.db.value().save(runner.db_key, data.choices())
            runner.interesting[origin] = Result(data.as_result())
        raise Error(msg)
    if data.status != Status.VALID:
        return None
    return encode_choices(data.nodes)


# ===----------------------------------------------------------------------=== #
# The fuzz loop
# ===----------------------------------------------------------------------=== #


def _keep_looking(runner: ConjectureRunner) -> Bool:
    """Whether to go on after a failure, looking for other bugs (as the
    generate phase does)."""
    if len(runner.interesting) == 0:
        return True
    if (
        not runner.settings.phases.shrink
        or not runner.settings.report_multiple_bugs
    ):
        return False
    if (
        runner.first_bug_found_ns >= 0
        and perf_counter_ns() - runner.first_bug_found_ns
        > MORE_BUGS_SECONDS * 1_000_000_000
    ):
        return False
    return runner.call_count < min(
        runner.first_bug_found_at + 1000, runner.last_bug_found_at * 2
    )


struct FuzzReport(Copyable, Writable):
    """What a run of `FuzzTarget.fuzz` did, when it found no failure."""

    var inputs: Int
    """Test cases run."""
    var valid: Int
    """Test cases that ran to completion."""
    var corpus: Int
    """Test cases kept for covering something new."""
    var features: Int
    """Distinct features covered (see `fuzz`)."""
    var max_count: Int
    """The highest count at any `count` site (0 if the test counts
    nothing)."""
    var seconds: Float64

    def __init__(out self):
        self.inputs = 0
        self.valid = 0
        self.corpus = 0
        self.features = 0
        self.max_count = 0
        self.seconds = 0

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            self.inputs,
            " inputs (",
            self.valid,
            " valid) in ",
            Float64(Int(self.seconds * 10)) / 10,
            "s; corpus of ",
            self.corpus,
            " covering ",
            self.features,
            " features",
        )
        if self.max_count > 0:
            writer.write("; highest count ", self.max_count)


struct _Fuzzer(Movable):
    """A fuzz target's runner and its corpus, kept between calls so that
    fuzzing resumes where it stopped (`fuzz` again, or `fuzz_all`'s
    slices)."""

    var runner: ConjectureRunner
    var corpus: CoveragePool
    var started: Bool
    var done: Bool
    """Nothing more to do: the test failed (and doesn't look for other
    bugs) or every test case has been tried."""
    var ns: Int
    """Time spent fuzzing."""
    var next_progress: Int
    var last_new: Int
    """`runner.call_count` when the corpus last covered a new feature."""

    def __init__(out self, var test_fn: TestFunction, settings: Settings):
        self.runner = ConjectureRunner(test_fn^, settings)
        self.corpus = CoveragePool()
        self.started = False
        self.done = False
        self.ns = 0
        self.next_progress = 0
        self.last_new = 0

    def _db_key(self) -> String:
        return self.runner.db_key + ".fuzz"

    def _use_db(self) -> Bool:
        return Bool(self.runner.db) and self.runner.db_key.byte_length() > 0

    def start(mut self) raises:
        """Replay saved failures, then seed the corpus: the simplest test
        case, then the corpus saved by earlier runs."""
        self.started = True
        self.next_progress = perf_counter_ns() + 5_000_000_000
        ref runner = self.runner
        runner.reuse_existing_examples()
        if len(runner.interesting) > 0:
            # report them now, as `given` does
            self.done = True
            return
        _ = self.corpus.add(
            runner.cached_test_function(
                List[ChoiceValue](), extend_simplest=True
            )
        )
        if self._use_db():
            var key = self._db_key()
            for choices in runner.db.value().fetch(key):
                if not self.corpus.add(runner.cached_test_function(choices)):
                    runner.db.value().delete(key, choices)
                for r in self.corpus.dropped:
                    runner.db.value().delete(key, r[].choices())
                self.corpus.dropped.clear()

    def run(mut self, stop_at: Int, max_inputs: Int, guided: Bool) raises:
        """Fuzz until `stop_at` (`perf_counter_ns`), or for `max_inputs`
        test cases, or until there's nothing more to do. Unless `guided`,
        every test case is generated afresh (the corpus only counts
        features)."""
        var t0 = perf_counter_ns()
        var calls0 = self.runner.call_count
        if not self.started:
            self.start()
        ref runner = self.runner
        var key = self._db_key()
        var use_db = self._use_db()
        var verbose = runner.settings.verbosity >= Verbosity.verbose
        while not self.done:
            if not _keep_looking(runner) or runner.tree.is_exhausted():
                self.done = True
                break
            if runner.call_count - calls0 >= max_inputs:
                break
            var now = perf_counter_ns()
            if now >= stop_at:
                break
            if verbose and now >= self.next_progress:
                self.next_progress = now + 5_000_000_000
                print(
                    String(
                        "proptest: fuzzing: ",
                        runner.call_count,
                        " inputs, corpus of ",
                        len(self.corpus.entries),
                        ", ",
                        len(self.corpus.freq),
                        " features",
                    )
                )
            runner.check_flaky()
            # the kit's steps (`Session`'s, over the runner), with the
            # corpus as the seed pool; unguided, it only counts features
            var parent: Optional[TestCase] = None
            if guided:
                parent = self.corpus.sample(runner.random)
            var tc: TestCase
            if parent:
                # moved out for the call: `donor` reads it while
                # `mutate_case` changes the runner, and both are parts of
                # `self`
                var corpus = self.corpus^

                def donor(k: Int) {corpus} -> Result:
                    return corpus.entries[k].result

                var mutation = mutate_case(
                    runner, parent.value(), len(corpus.entries), donor
                )
                self.corpus = corpus^
                tc = run_mutation(runner, mutation)
            else:
                tc = generate_case(runner)
            var known = self.corpus.seen + self.corpus.raised
            var kept = self.corpus.offer(tc, parent)
            if kept and use_db:
                runner.db.value().save(key, tc.result[].choices())
                for r in self.corpus.dropped:
                    runner.db.value().delete(key, r[].choices())
            self.corpus.dropped.clear()
            if self.corpus.seen + self.corpus.raised > known:
                self.last_new = runner.call_count
        self.ns += perf_counter_ns() - t0

    def report(self) -> FuzzReport:
        """Totals so far."""
        var r = FuzzReport()
        r.inputs = self.runner.call_count
        r.valid = self.runner.valid_count
        r.corpus = len(self.corpus.entries)
        r.features = len(self.corpus.freq)
        for item in self.corpus.max_count.items():
            r.max_count = max(r.max_count, item.value)
        r.seconds = Float64(self.ns) / 1e9
        return r^

    def since_new(self) -> Int:
        """Test cases run since the corpus last covered a new feature."""
        return self.runner.call_count - self.last_new

    def finished(self) -> Bool:
        """Whether the target has failed or has nothing more to try."""
        return self.done or len(self.runner.interesting) > 0

    def raise_failures(mut self, name: String) raises:
        """Shrink and raise the failures found, if any, as `given` does.
        Raise `Unsatisfiable` if every test case was rejected."""
        if self.runner.all_rejected():
            raise Error(self.runner.unsatisfiable_message())
        if len(self.runner.interesting) == 0:
            return
        var settings = self.runner.settings.copy()
        var report = RunReport()
        report.seed = self.runner.seed
        shrink_and_replay(self.runner, report, settings, name)
        _raise_failures(report, name, settings)


trait _Fuzzable:
    """A `FuzzTarget`, whatever its type: what `fuzz_all` needs of it."""

    def _handle(self) -> _Handle:
        ...


comptime _FuzzerPtr = Pointer[_Fuzzer, MutUntrackedOrigin]


struct _Handle(Copyable):
    """A fuzz target's state, for `fuzz_all` (valid while the target
    is)."""

    var fuzzer: _FuzzerPtr
    var quiet: Bool
    var name: String

    def __init__(out self, fuzzer: _FuzzerPtr, quiet: Bool, name: String):
        self.fuzzer = fuzzer
        self.quiet = quiet
        self.name = name


struct FuzzTarget[P: Movable & Deinitable](Movable, _Fuzzable):
    """A property to run once per input from a fuzzer, or to fuzz; see
    `fuzz_target`.

    `P` is the type of the test and its strategies, which the target owns:
    it keeps alive whatever the test captures by reference. The target
    keeps its corpus between calls to `fuzz`.
    """

    var _parts: Pointer[Self.P, MutUntrackedOrigin]
    var _fuzzer: _FuzzerPtr
    """The runner and corpus, on the heap so that `fuzz_all`'s handles
    stay valid."""
    var _verbose: Bool
    var _quiet: Bool
    var _name: String

    def __init__[
        F: def(mut ConjectureData) raises
    ](
        out self,
        parts: Pointer[Self.P, MutUntrackedOrigin],
        var test_fn: F,
        settings: Settings,
        name: String,
    ):
        """Take ownership of `parts` (a heap allocation), and run
        `test_fn`, which reads them through its pointer."""
        self._fuzzer = unsafe_alloc[_Fuzzer](1)
        self._fuzzer.unsafe_write(_Fuzzer(TestFunction(test_fn^), settings))
        self._parts = parts
        self._verbose = settings.verbosity >= Verbosity.verbose
        self._quiet = settings.verbosity == Verbosity.quiet
        self._name = name

    def __deinit__(deinit self):
        _ = self._fuzzer.unsafe_take_pointee()
        self._fuzzer.unsafe_free()
        _ = self._parts.unsafe_take_pointee()
        self._parts.unsafe_free()

    def totals(self) -> FuzzReport:
        """What fuzzing this target has done so far, over every `fuzz` and
        `fuzz_all` call."""
        return self._fuzzer[].report()

    def _handle(self) -> _Handle:
        return _Handle(self._fuzzer, self._quiet, self._name)

    def name(self) -> String:
        """The target's name: its call site, or `Settings.database_key`."""
        return self._name

    def fuzz_one_input(
        mut self, buffer: Span[UInt8, _]
    ) raises -> Optional[List[UInt8]]:
        """Run the test once, reading its inputs from `buffer` (at most
        `Settings.max_test_case_size` bytes of it).

        Returns None if `buffer` doesn't make a valid test case (it ran
        out, or `assume` or a filter rejected it). Returns the canonical
        bytes for the test case if the test passed: the shortest input
        that replays it, which a fuzzer can keep in place of `buffer`.
        Raises the test's error if it failed, after saving the failing
        example to the database (if it's the simplest seen so far for that
        error).
        """
        return _fuzz_one(self._fuzzer[].runner, List[UInt8](buffer))

    def fuzz(
        mut self,
        seconds: Float64 = 60,
        *,
        max_inputs: Optional[Int] = None,
        guided: Bool = True,
        energy: Int = 1,
    ) raises -> FuzzReport:
        """Fuzz the test for `seconds` (or `max_inputs` test cases, if
        that comes first), then shrink and report any failures as `given`
        does.

        Like a coverage-guided fuzzer, it keeps a corpus of the test cases
        that covered something new, and runs variants of them: runs of
        values replaced (at random, by boundary values such as 0, -1, 2**31
        or NaN, or by their simplest values), runs of bytes or characters
        overwritten within a string, and spans of choices spliced from one
        test case into another, deleted, duplicated, or cut off. Proptest can't see the test's code
        coverage, so a test case's coverage is what its strategies did:
        each pair of strategies (one drawing from the other), with roughly
        how often, and each `event`. Improving a `target` score counts too.

        The corpus keeps, for each feature, the simplest test case that
        covered it (and for each `target` label, the best scorer, and for
        each `data.count` site, the highest count, as PerfFuzz does), and
        picks entries to mutate by the rarity of their features, so the
        test cases that reach rarely covered code get most of the work.
        A test case rejected by `assume` or a filter is kept too if it
        covered a feature no valid test case has (Zest's validity
        fuzzing).

        With `guided=False`, every test case is generated afresh and the
        corpus only counts features: a baseline for how much the guidance
        helps. With `energy=n`, each entry picked is mutated `n` times in
        a row before the next pick (`CoveragePool`'s energy); the default
        picks for every mutation.

        Values drawn with `traced(...)` record what they're compared
        with: the loop tries setting a choice to the value its traced
        value was compared with, and counts getting closer than before at
        a comparison as a new feature. With `Settings.dictionary`, it
        inserts the dictionary's tokens into strings and byte strings, and
        sets integers to the tokens that are numbers.

        The corpus stays with the target, so calling `fuzz` again goes on
        where it stopped. With a database, failures go to the test's
        `database_key` and the corpus to `<database_key>.fuzz`, so the
        next run starts where this one stopped too. Raises the shrunk
        failures if it found any, and `Unsatisfiable` (as `given` does) if
        every test case so far was rejected; returns what it did
        otherwise.
        """
        if energy < 1:
            raise Error("InvalidArgument: energy must be positive")
        ref f = self._fuzzer[]
        f.corpus.energy = energy
        var before = f.report()
        var stop_at = perf_counter_ns() + Int(seconds * 1e9)
        f.run(stop_at, max_inputs.or_else(Int.max), guided)
        f.raise_failures(self._name)
        var r = f.report()
        r.inputs -= before.inputs
        r.valid -= before.valid
        r.seconds -= before.seconds
        if self._verbose:
            print(String("proptest: fuzzed ", r))
        return r^


comptime _SLICE_NS = 100_000_000
"""How long `fuzz_all` runs a target before choosing again."""
comptime _SLICE_INPUTS = 250
"""... or how many test cases, whichever comes first."""
comptime _FIRST_SLICE_INPUTS = 50
"""A target's first slice, enough to estimate its rate."""
comptime _EXPLORE = 10
"""One choice in this many is a target at random."""


def _discovery_rate(since_new: Int, busy_ns: Int, inputs: Int) -> Float64:
    """New features a target is expected to find per second: the chance
    that its next test case covers something new, estimated as one over
    the number of test cases since it last did, divided by its time per
    test case."""
    var p_new = 1.0 / Float64(since_new + 1)
    var per_input = Float64(busy_ns) / 1e9 / Float64(max(inputs, 1))
    return p_new / max(per_input, 1e-7)


def _run_delay_ns() -> Int:
    """How long this thread has spent waiting for a CPU, in ns: the second
    field of Linux's `/proc/thread-self/schedstat`, or 0 where there's no
    such file."""
    try:
        with open("/proc/thread-self/schedstat", "r") as f:
            var fields = f.read().split()
            if len(fields) >= 2:
                return Int(String(fields[1]))
    except:
        pass
    return 0


def fuzz_all[
    *Ts: _Fuzzable
](
    mut *targets: *Ts,
    seconds: Float64 = 60,
    max_inputs: Optional[Int] = None,
    verbose: Bool = False,
) raises -> List[FuzzReport]:
    """Fuzz several targets for `seconds` between them (or `max_inputs`
    test cases in all), giving the time to those finding new behavior
    fastest, as HypoFuzz does.

    Time goes out in slices of 0.1 s (or 250 test cases; 50 for a
    target's first). After each target has had one, each slice goes to the target with the highest
    expected rate of new features: the chance that its next test case
    covers a new one, estimated as one over the number of test cases
    since it last did (HypoFuzz's "since new coverage"), divided by its
    time per test case. That time leaves out time spent waiting for a
    CPU (on Linux), so a target whose slices the OS preempts under load
    doesn't look slow. One slice in ten goes to a target
    at random, so none is starved by a bad estimate. A target that fails,
    or has run every test case it can, gets no more slices (so, unlike
    `fuzz`, it doesn't go on looking for other bugs).

    Each target keeps its corpus (and saves it to the database) as with
    `fuzz`. A failure is shrunk when found, with a line saying so (unless
    the target's verbosity is quiet), and the failures are raised
    together at the end, once the others have had their time, along with
    `Unsatisfiable` for a target whose every test case was rejected. Returns what each
    target did, in order; with `verbose`, prints each target's totals at
    the end.
    """
    var hs = List[_Handle]()
    comptime for i in range(targets.__len__()):
        hs.append(targets[i]._handle())
    var n = len(hs)
    if n == 0:
        return List[FuzzReport]()
    var stop_at = perf_counter_ns() + Int(seconds * 1e9)
    var budget = max_inputs.or_else(Int.max)
    var rnd = Random(UInt64(perf_counter_ns()))
    var before = List[FuzzReport]()
    var stopped = List[Bool]()
    var tried = List[Bool]()
    var busy_ns = List[Int](length=n, fill=0)
    var ran = List[Int](length=n, fill=0)
    for i in range(n):
        before.append(hs[i].fuzzer[].report())
        stopped.append(False)
        tried.append(False)
    var failures = List[String]()
    var used = 0
    while used < budget and perf_counter_ns() < stop_at:
        var live = List[Int]()
        for i in range(n):
            if not stopped[i]:
                live.append(i)
        if len(live) == 0:
            break
        var pick = -1
        for i in live:
            if not tried[i]:
                pick = i
                break
        if pick < 0:
            if rnd.below(_EXPLORE) == 0:
                pick = live[Int(rnd.below(UInt64(len(live))))]
            else:
                var best = -1.0
                for i in live:
                    var rate = _discovery_rate(
                        hs[i].fuzzer[].since_new(), busy_ns[i], ran[i]
                    )
                    if rate > best:
                        best = rate
                        pick = i
        var slice = _SLICE_INPUTS if tried[pick] else _FIRST_SLICE_INPUTS
        tried[pick] = True
        ref h = hs[pick]
        ref f = h.fuzzer[]
        var calls0 = f.report().inputs
        var t0 = perf_counter_ns()
        var waited0 = _run_delay_ns()
        f.run(
            min(stop_at, perf_counter_ns() + _SLICE_NS),
            min(slice, budget - used),
            True,
        )
        var waited = _run_delay_ns() - waited0
        busy_ns[pick] += max(perf_counter_ns() - t0 - waited, 0)
        var calls = f.report().inputs - calls0
        ran[pick] += calls
        used += calls
        if f.finished():
            stopped[pick] = True
            try:
                f.raise_failures(h.name)
            except e:
                var msg = String(e)
                failures.append(msg)
                if not h.quiet:
                    print(
                        String(
                            "proptest: fuzz_all: ",
                            h.name,
                            " failed (reported at the end)",
                        )
                    )
    for i in range(n):
        # a target whose every test case was rejected doesn't pass
        if not stopped[i] and hs[i].fuzzer[].runner.all_rejected():
            failures.append(
                String(
                    hs[i].name,
                    ": ",
                    hs[i].fuzzer[].runner.unsatisfiable_message(),
                )
            )
    var out = List[FuzzReport]()
    for i in range(n):
        ref h = hs[i]
        var r = h.fuzzer[].report()
        r.inputs -= before[i].inputs
        r.valid -= before[i].valid
        r.seconds -= before[i].seconds
        if verbose:
            print(String("proptest: ", h.name, ": ", r))
        out.append(r^)
    if len(failures) > 0:
        var msg = String()
        for i in range(len(failures)):
            if i > 0:
                msg += "\n\n"
            msg += failures[i]
        raise Error(msg)
    return out^


@always_inline
def fuzz_target_data[
    T: def(mut ConjectureData) raises
](
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[T]]:
    """A fuzz target for a test that draws its own data (as `given_data`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[T]](1)
    parts.unsafe_write(Tuple(test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        data.report_draws = True
        ref p = parts[]
        p[0](data)

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )


@always_inline
def fuzz_target[
    S1: Strategy, //, T: def(S1.Value) raises
](
    var s1: S1,
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[S1, T]]:
    """A fuzz target running `test(x)` for `x` from `s1` (as `given`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[S1, T]](1)
    parts.unsafe_write(Tuple(s1^, test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        ref p = parts[]
        var a = data.draw(p[0])
        var mark = len(data.notes)
        if data.is_final:
            _log_given(data, [format_value(a)])
        try:
            p[1](a)
        finally:
            if data.is_final:
                _note_given(data, [format_value(a)], at=mark)

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )


@always_inline
def fuzz_target[
    S1: Strategy, S2: Strategy, //, T: def(S1.Value, S2.Value) raises
](
    var s1: S1,
    var s2: S2,
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[S1, S2, T]]:
    """A fuzz target for `test` over two strategies (as `given`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[S1, S2, T]](1)
    parts.unsafe_write(Tuple(s1^, s2^, test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        ref p = parts[]
        var a = data.draw(p[0])
        var b = data.draw(p[1])
        var mark = len(data.notes)
        if data.is_final:
            _log_given(data, [format_value(a), format_value(b)])
        try:
            p[2](a, b)
        finally:
            if data.is_final:
                _note_given(data, [format_value(a), format_value(b)], at=mark)

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )


@always_inline
def fuzz_target[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value) raises,
](
    var s1: S1,
    var s2: S2,
    var s3: S3,
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[S1, S2, S3, T]]:
    """A fuzz target for `test` over three strategies (as `given`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[S1, S2, S3, T]](1)
    parts.unsafe_write(Tuple(s1^, s2^, s3^, test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        ref p = parts[]
        var a = data.draw(p[0])
        var b = data.draw(p[1])
        var c = data.draw(p[2])
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data, [format_value(a), format_value(b), format_value(c)]
            )
        try:
            p[3](a, b, c)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [format_value(a), format_value(b), format_value(c)],
                    at=mark,
                )

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )


@always_inline
def fuzz_target[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    S4: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value, S4.Value) raises,
](
    var s1: S1,
    var s2: S2,
    var s3: S3,
    var s4: S4,
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[S1, S2, S3, S4, T]]:
    """A fuzz target for `test` over four strategies (as `given`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[S1, S2, S3, S4, T]](1)
    parts.unsafe_write(Tuple(s1^, s2^, s3^, s4^, test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        ref p = parts[]
        var a = data.draw(p[0])
        var b = data.draw(p[1])
        var c = data.draw(p[2])
        var d = data.draw(p[3])
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data,
                [
                    format_value(a),
                    format_value(b),
                    format_value(c),
                    format_value(d),
                ],
            )
        try:
            p[4](a, b, c, d)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [
                        format_value(a),
                        format_value(b),
                        format_value(c),
                        format_value(d),
                    ],
                    at=mark,
                )

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )


@always_inline
def fuzz_target[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    S4: Strategy,
    S5: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value, S4.Value, S5.Value) raises,
](
    var s1: S1,
    var s2: S2,
    var s3: S3,
    var s4: S4,
    var s5: S5,
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[S1, S2, S3, S4, S5, T]]:
    """A fuzz target for `test` over five strategies (as `given`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[S1, S2, S3, S4, S5, T]](1)
    parts.unsafe_write(Tuple(s1^, s2^, s3^, s4^, s5^, test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        ref p = parts[]
        var a = data.draw(p[0])
        var b = data.draw(p[1])
        var c = data.draw(p[2])
        var d = data.draw(p[3])
        var e = data.draw(p[4])
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data,
                [
                    format_value(a),
                    format_value(b),
                    format_value(c),
                    format_value(d),
                    format_value(e),
                ],
            )
        try:
            p[5](a, b, c, d, e)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [
                        format_value(a),
                        format_value(b),
                        format_value(c),
                        format_value(d),
                        format_value(e),
                    ],
                    at=mark,
                )

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )


@always_inline
def fuzz_target[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    S4: Strategy,
    S5: Strategy,
    S6: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value, S4.Value, S5.Value, S6.Value) raises,
](
    var s1: S1,
    var s2: S2,
    var s3: S3,
    var s4: S4,
    var s5: S5,
    var s6: S6,
    var test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> FuzzTarget[Tuple[S1, S2, S3, S4, S5, S6, T]]:
    """A fuzz target for `test` over six strategies (as `given`)."""
    var loc = location.value() if location else call_location()

    var parts = unsafe_alloc[Tuple[S1, S2, S3, S4, S5, S6, T]](1)
    parts.unsafe_write(Tuple(s1^, s2^, s3^, s4^, s5^, s6^, test^))

    def run_one(mut data: ConjectureData) raises {var parts}:
        ref p = parts[]
        var a = data.draw(p[0])
        var b = data.draw(p[1])
        var c = data.draw(p[2])
        var d = data.draw(p[3])
        var e = data.draw(p[4])
        var f = data.draw(p[5])
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data,
                [
                    format_value(a),
                    format_value(b),
                    format_value(c),
                    format_value(d),
                    format_value(e),
                    format_value(f),
                ],
            )
        try:
            p[6](a, b, c, d, e, f)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [
                        format_value(a),
                        format_value(b),
                        format_value(c),
                        format_value(d),
                        format_value(e),
                        format_value(f),
                    ],
                    at=mark,
                )

    return FuzzTarget(
        parts, run_one, _resolve_settings(settings, loc), String(loc)
    )
