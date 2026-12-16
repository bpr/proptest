# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""A kit for writing your own property runner, after "Programmable
Property-Based Testing" (Keles et al., ICFP 2026).

`given`, `run_test` and the fuzz loop are runners: loops that generate
test cases, run them, mutate the interesting ones, and shrink and report
failures. A `Session` exposes those steps, so that a runner of your own
is a short loop:

```mojo
var s = Session(test)
for _ in range(1000):
    if s.generate().failed():
        break
s.raise_failures()  # shrinks, replays and raises, as `given` does
```

Every input is a choice sequence (`Choices`): the values a test case
drew, which replay to the same input. `generate` draws one afresh,
`run` replays one, `mutate` makes a variant of one, and `shrink`
minimizes a failing one. A `TestCase` is the outcome.

On every test case it runs, a session does what the engine does:
- caches the test case, and records it in the data tree;
- keeps the simplest failure per origin, and saves failures to the
  database;
- learns comparison constants;
- raises `FlakyStrategyDefinition` or `Flaky` when the same choices
  behave differently.

It runs no health checks, targeting phases or workers.
"""

from std.memory.alloc import unsafe_alloc
from std.reflection import call_location, SourceLocation
from std.time import perf_counter_ns

from proptest.core import (
    _check_deadline,
    _raise_failures,
    _resolve_settings,
    shrink_and_replay,
)
from proptest.internal.choice import ChoiceValue, sort_key_less
from proptest.internal.data import ConjectureData, Result, Status
from proptest.internal.datatree import DataTree, CLEAR_TREE_AT
from proptest.internal.engine import ConjectureRunner, RunReport, TestFunction
from proptest.internal.exec_index import ExecIndex
from proptest.internal.mutate import (
    choice_keys,
    mutate as _mutate_choices,
    test_case_features,
)
from proptest.internal.random import Random
from proptest.internal.shrinker import Shrinker
from proptest.settings import Settings

comptime Choices = List[ChoiceValue]
"""A choice sequence: the values a test case drew, in order."""


struct TestCase(ImplicitlyCopyable, Writable):
    """A test case that has run: its choices and what happened. Cheap to
    copy (the result is shared)."""

    var result: Result
    var _error: String

    def __init__(out self, result: Result, error: String):
        self.result = result
        self._error = error

    def status(self) -> Status:
        """`Status.VALID`, `INVALID` (rejected by `assume` or a filter),
        `OVERRUN` (ran out of choices, or too large) or `INTERESTING`
        (failed)."""
        return self.result[].status

    def failed(self) -> Bool:
        return self.result[].status == Status.INTERESTING

    def origin(self) -> String:
        """Which bug a failure is: the `file:line:col: Kind` its error
        came from. Empty unless it failed."""
        return self.result[].interesting_origin

    def error(self) -> String:
        """The error a failure raised (for a test case answered from the
        cache, the error recorded for its origin). Empty unless it
        failed."""
        return self._error

    def choices(self) -> Choices:
        return self.result[].choices()

    def size(self) -> Int:
        """The number of choices."""
        return len(self.result[].nodes)

    def simpler_than(self, other: TestCase) -> Bool:
        """Whether this test case comes before `other` in the order the
        shrinker minimizes (fewer choices, then simpler ones)."""
        return sort_key_less(self.result[].nodes, other.result[].nodes)

    def features(self) -> List[UInt64]:
        """What the test case covered, as hashes: each pair of a strategy
        and the strategy that drew it (with a bucketed count), each event
        and `feature`, and how close each comparison with a `Traced`
        value came to equality. The fuzz loop's corpus keys on these."""
        return test_case_features(self.result[])

    def score(self, label: String = "") -> Optional[Float64]:
        """The score the test observed with `data.target(score, label)`."""
        return self.result[].target_observations.get(label)

    def events(self) -> List[String]:
        """The events the test case recorded (`data.event`)."""
        return self.result[].events.copy()

    def write_to(self, mut writer: Some[Writer]):
        writer.write("TestCase(", self.result[].status, ", [")
        ref nodes = self.result[].nodes
        for k in range(len(nodes)):
            if k > 0:
                writer.write(", ")
            writer.write(nodes[k].value)
        writer.write("])")


struct Mutation(Copyable):
    """A variant of a test case's choices, from `Session.mutate`."""

    var choices: Choices
    var by_key: Bool
    """Only values changed, so `Session.run` replays it by execution
    index: each value goes to the draw its parent's value at the same
    position went to, even if a changed length or branch moves draws."""
    var parent: TestCase

    def __init__(
        out self, var choices: Choices, by_key: Bool, parent: TestCase
    ):
        self.choices = choices^
        self.by_key = by_key
        self.parent = parent.copy()


struct Session[F: def(mut ConjectureData) raises](Movable):
    """A test function and the engine state for running it: the seed and
    random source, the cache, the data tree, the database, and the
    failures found.

    Before the first test case it runs, or the first report, a session
    replays the failures saved in the database (as `given` does), so a
    failure found by an earlier run is found again whatever the loop
    does. `Settings(phases=Phases(reuse=False))` or `database=None`
    turns this off.

    `F` is the test's type: the session owns the test, so that whatever
    the test captures by reference stays alive as long as the session
    (the engine itself holds the test type-erased, as `FuzzTarget`
    does)."""

    var _test: Pointer[Self.F, MutUntrackedOrigin]
    """The test, on the heap, where the engine's `TestFunction` reads
    it."""
    var _runner: ConjectureRunner
    var _name: String
    var random: Random
    """A random source for the runner's own decisions, derived from the
    seed (`Settings.seed`), separate from the one generation uses."""
    var _replayed: Bool
    """Whether the failures saved in the database were replayed."""

    @always_inline
    def __init__(
        out self,
        var test: Self.F,
        settings: Settings = Settings(),
        *,
        location: Optional[SourceLocation] = None,
    ) raises:
        """A session for `test`, which draws its own data, as with
        `given_data`. The name (in reports) and the default database key
        are the call site."""
        var loc = location.value() if location else call_location()
        var s = _resolve_settings(settings, loc)
        var deadline = s.deadline_ns()
        var parts = unsafe_alloc[Self.F](1)
        parts.unsafe_write(test^)

        # captures by value: it outlives this function
        def run_one(mut data: ConjectureData) raises {var parts, var deadline}:
            data.report_draws = True
            var start = perf_counter_ns()
            var drawn_before = data.draw_time_ns
            parts[](data)
            # time spent drawing data doesn't count against the deadline
            _check_deadline(
                data, start + (data.draw_time_ns - drawn_before), deadline
            )

        self._test = parts
        self._runner = ConjectureRunner(TestFunction(run_one), s)
        self._name = String(loc)
        self.random = Random(self._runner.seed ^ 0x5E5510_4B17)
        self._replayed = False

    def __deinit__(deinit self):
        _ = self._test.unsafe_take_pointee()
        self._test.unsafe_free()

    # ===------------------------------------------------------------------=== #
    # Running test cases
    # ===------------------------------------------------------------------=== #

    def _replay_saved(mut self):
        """Replay the saved failures, once, before anything else runs."""
        if not self._replayed:
            self._replayed = True
            self._runner.reuse_existing_examples()

    def generate(mut self) raises -> TestCase:
        """Run a test case drawn afresh: random choices, after a prefix no
        earlier test case started with (the data tree's novel prefix).
        Once every test case has been tried (`exhausted`), the choices
        are all random, and may repeat."""
        self._replay_saved()
        return generate_case(self._runner)

    def simplest(mut self) raises -> TestCase:
        """Run the test case made of the simplest choices."""
        self._replay_saved()
        return simplest_case(self._runner)

    def run(mut self, choices: Choices, *, extend: Int = 0) raises -> TestCase:
        """Run the test on `choices`, or answer from the cache. A choice
        the test's draw doesn't permit is replaced by a permitted one
        (clamped); if the test draws more than `choices` holds, it
        overruns. With `extend > 0`, up to that many random choices are
        drawn past the end instead; with `extend < 0`, any number."""
        self._replay_saved()
        return run_choices(self._runner, choices, extend)

    def run(mut self, mutation: Mutation) raises -> TestCase:
        """Run a mutation: by execution index if it changed only values
        (`Mutation.by_key`), otherwise as `run(choices)` with random
        choices drawn past the end, if the test asks for more."""
        self._replay_saved()
        return run_mutation(self._runner, mutation)

    # ===------------------------------------------------------------------=== #
    # Making candidates
    # ===------------------------------------------------------------------=== #

    def mutate(
        mut self, parent: TestCase, donor: Optional[TestCase] = None
    ) -> Mutation:
        """A variant of `parent`, as the fuzz loop makes them: runs of
        values replaced (redrawn, set to a boundary, or overwritten in
        part), values from the test's comparisons or the dictionary
        substituted, then maybe a span deleted, duplicated, cut off (the
        rest is drawn at random), or replaced by a span with the same
        label from `donor` (from `parent` itself by default)."""
        var from_result = donor.value().result if donor else parent.result

        def give(k: Int) {from_result} -> Result:
            return from_result

        return mutate_case(self._runner, parent, 1, give)

    # ===------------------------------------------------------------------=== #
    # Failures
    # ===------------------------------------------------------------------=== #

    def shrink(
        mut self, failure: TestCase, *, max_calls: Int = -1
    ) raises -> TestCase:
        """Shrink a failing test case with the integrated shrinker, to the
        simplest failure of the same origin it can find (in at most
        `max_calls` test cases, if not negative), then the values drawn
        with `with_shrinker` with their shrink functions."""
        return shrink_case(self._runner, failure, max_calls)

    def failures(mut self) -> List[TestCase]:
        """The simplest failure found so far for each origin, in the order
        the origins were found. Saved failures that still fail are among
        them, from the start."""
        self._replay_saved()
        return failure_cases(self._runner)

    def report(mut self) raises -> RunReport:
        """Shrink the failures found (as `Settings.phases` and
        `report_multiple_bugs` say), replay each shrunk one with its notes,
        and return the report, as `run_test` does."""
        self._replay_saved()
        var report = RunReport()
        report.seed = self._runner.seed
        var settings = self._runner.settings.copy()
        shrink_and_replay(self._runner, report, settings, self._name)
        return report^

    def raise_failures(mut self) raises:
        """`report()`, then raise its failures as `given` does (nothing if
        there are none). If test cases ran and every one was rejected (by
        `assume` or a filter) or overran, raise `Unsatisfiable`, as
        `given` does, rather than pass."""
        self._replay_saved()
        if self._runner.all_rejected():
            raise Error(self._runner.unsatisfiable_message())
        var report = self.report()
        _raise_failures(report, self._name, self._runner.settings)

    def reuse(mut self):
        """Replay the failures saved in the database now, if the session
        hasn't yet (it does before the first test case it runs). Those
        that no longer fail are deleted."""
        self._replay_saved()

    # ===------------------------------------------------------------------=== #
    # State
    # ===------------------------------------------------------------------=== #

    def name(self) -> String:
        """The session's name in reports: its call site."""
        return self._name

    def seed(self) -> UInt64:
        return self._runner.seed

    def calls(self) -> Int:
        """Test cases run (not counting answers from the cache)."""
        return self._runner.call_count

    def valid(self) -> Int:
        return self._runner.valid_count

    def invalid(self) -> Int:
        return self._runner.invalid_count

    def exhausted(self) -> Bool:
        """Whether every test case the test can tell apart has been
        run."""
        return self._runner.tree.is_exhausted()


# ===----------------------------------------------------------------------=== #
# The steps, over the engine
# ===----------------------------------------------------------------------=== #
# `Session`'s methods call these, and so does the fuzz loop, which owns its
# runner without a `Session`. They take no type parameters (but
# `mutate_case`'s donor), so a file compiles them once, however many
# sessions it has.


def _before(mut runner: ConjectureRunner):
    if len(runner.tree.nodes) > CLEAR_TREE_AT:
        runner.tree = DataTree()


def _case(
    mut runner: ConjectureRunner, result: Result, calls_before: Int
) raises -> TestCase:
    runner.check_flaky()
    var error = String()
    if result[].status == Status.INTERESTING:
        if runner.call_count > calls_before:
            error = runner.last_error
        else:
            error = runner.interesting_errors.get(
                result[].interesting_origin, String()
            )
    return TestCase(result, error)


def generate_case(mut runner: ConjectureRunner) raises -> TestCase:
    """`Session.generate`."""
    _before(runner)
    var prefix = Choices()
    if not runner.tree.is_exhausted():
        prefix = runner.tree.generate_novel_prefix(runner.tree_provider)
    var calls = runner.call_count
    var data = runner.new_data(prefix^)
    var result = runner.test_function(data)
    return _case(runner, result, calls)


def simplest_case(mut runner: ConjectureRunner) raises -> TestCase:
    """`Session.simplest`."""
    _before(runner)
    var calls = runner.call_count
    var result = runner.cached_test_function(Choices(), extend_simplest=True)
    return _case(runner, result, calls)


def run_choices(
    mut runner: ConjectureRunner, choices: Choices, extend: Int
) raises -> TestCase:
    """`Session.run(choices)`."""
    _before(runner)
    var calls = runner.call_count
    var result = runner.cached_test_function(choices, extend=extend)
    return _case(runner, result, calls)


def run_mutation(
    mut runner: ConjectureRunner, mutation: Mutation
) raises -> TestCase:
    """`Session.run(mutation)`."""
    _before(runner)
    var calls = runner.call_count
    if not mutation.by_key:
        var result = runner.cached_test_function(mutation.choices, extend=-1)
        return _case(runner, result, calls)
    # the parent's keys are computed once, and kept on its result
    ref parent = mutation.parent.result[]
    if len(parent.exec_keys) != len(parent.nodes):
        var computed = choice_keys(parent)
        parent.exec_keys = computed^
    ref keys = parent.exec_keys
    var values = Dict[UInt64, ChoiceValue]()
    for k in range(min(len(keys), len(mutation.choices))):
        values[keys[k]] = mutation.choices[k].copy()
    var data = runner.new_data(Choices())
    data.exec_index = ExecIndex(values^)
    var result = runner.test_function(data)
    return _case(runner, result, calls)


def mutate_case[
    D: def(Int) -> Result
](
    mut runner: ConjectureRunner, parent: TestCase, donors: Int, donor: D
) -> Mutation:
    """`Session.mutate`, splicing from one of `donor(0)` to
    `donor(donors - 1)` (picked only if the mutation splices)."""
    var by_key = False
    var choices = _mutate_choices(runner, parent.result, by_key, donors, donor)
    return Mutation(choices^, by_key, parent)


def shrink_case(
    mut runner: ConjectureRunner, failure: TestCase, max_calls: Int
) raises -> TestCase:
    """`Session.shrink`."""
    if not failure.failed():
        raise Error("InvalidArgument: Session.shrink takes a failing test case")
    var sh = Shrinker(runner^, failure.result)
    if max_calls >= 0:
        sh.call_limit = sh.runner.call_count + max_calls
    try:
        sh.shrink()
        sh.shrink_values()
    except e:
        runner = sh^.release()
        raise e^
    var best = sh.target
    var value_shrunk = sh.took_value_steps()
    runner = sh^.release()
    runner.check_flaky()
    if value_shrunk:
        # the runner keeps the simplest choices per origin; a value-level
        # shrink sorts above them, but is what to report
        runner.interesting[best[].interesting_origin] = best
    return TestCase(
        best,
        runner.interesting_errors.get(best[].interesting_origin, String()),
    )


def failure_cases(runner: ConjectureRunner) -> List[TestCase]:
    """`Session.failures`."""
    var out = List[TestCase]()
    for origin in runner.origins:
        var r = runner.interesting.get(origin)
        if r:
            out.append(
                TestCase(
                    r.value(), runner.interesting_errors.get(origin, String())
                )
            )
    return out^
