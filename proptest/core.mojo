# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Running property-based tests: `given`, `find`, `assume` and friends.

Port of `hypothesis.core` and `hypothesis.control`. Hypothesis's `@given`
decorator becomes a function that takes the strategies and the test:

```mojo
from proptest import given, integers, lists
from std.testing import assert_equal

def test_reverse_twice() raises:
    def prop(xs: List[Int]) raises:
        var ys = xs.copy()
        ys.reverse()
        ys.reverse()
        assert_equal(xs, ys)
    given(lists(integers()), prop)
```

If the property fails, `given` shrinks the failure and raises an `Error`
describing the minimal falsifying example and the original error.
"""

from std.benchmark import keep
from std.reflection import call_location, SourceLocation

from proptest.internal.data import (
    ConjectureData,
    Result,
    Status,
    UNSATISFIED_ASSUMPTION,
    signed_message,
)
from proptest.internal.engine import (
    ConjectureRunner,
    TestFunction,
    RunReport,
    MAX_SHRINKING_SECONDS,
)
from proptest.internal.statistics import (
    Statistics,
    COVERAGE_SUFFICIENT,
    COVERAGE_INSUFFICIENT,
)
from proptest.internal.shrinker import Shrinker
from proptest.internal.crash import crash_hint
from proptest.internal.choice import ChoiceValue, sort_key_less
from std.memory import ArcPointer
from proptest.internal.provider import Provider, Constants
from proptest.internal.random import Random
from proptest.database import choices_to_string, encode_blob, decode_blob
from std.time import perf_counter_ns
from std.collections import Set
from proptest.settings import Settings, Verbosity, HealthCheck
from proptest.strategies.strategy import Strategy, Drawable, format_value
from proptest.strategies.types import from_type


# ===----------------------------------------------------------------------=== #
# Inside a test
# ===----------------------------------------------------------------------=== #


def assume(condition: Bool) raises:
    """Reject the current example if `condition` is false. Rejected examples
    don't count towards `max_examples`; if too many are rejected the test
    fails a health check."""
    if not condition:
        raise Error(UNSATISFIED_ASSUMPTION)


@always_inline
def fail(
    msg: String,
    *,
    signature: String = "",
    location: Optional[SourceLocation] = None,
) raises:
    """Fail the test with `msg`. Like the `std.testing` assertions, the error
    records where it was raised, which proptest uses to tell distinct bugs
    apart. With a `signature`, the failure is named instead: failures
    with the same name are the same bug wherever they were raised (see
    `ConjectureData.signature`)."""
    var loc = location.value() if location else call_location()
    var text = loc.prefix(String("AssertionError: ", msg))
    if signature.byte_length() > 0:
        text = signed_message(signature, text)
    raise Error(text)


def with_signature(name: String, error: Error) -> Error:
    """`error`, named `name`: re-raise it from a test, and failures with
    the same name are the same bug wherever they were raised (see
    `ConjectureData.signature`). Use it to name the errors of code the
    test calls:

    ```
    try:
        parse(text)
    except e:
        raise with_signature("parse error", e)
    ```
    """
    return Error(signed_message(name, String(error)))


# ===----------------------------------------------------------------------=== #
# The driver
# ===----------------------------------------------------------------------=== #


def _resolve_settings(
    settings: Settings, location: SourceLocation
) raises -> Settings:
    var s = settings.with_env_overrides()
    if s.max_test_case_size and s.max_test_case_size.value() < 1:
        raise Error(
            String(
                "InvalidArgument: Settings.max_test_case_size must be",
                " positive (or None for no limit), not ",
                s.max_test_case_size.value(),
            )
        )
    if s.database_key.byte_length() == 0:
        s.database_key = String(location)
    return s^


@inline(.never)
def before_minimal_test_case(name: String):
    """Called just before a shrunk failure is replayed for the last time
    (RapidCheck's `rc::beforeMinimalTestCase`). It does nothing; set a
    breakpoint on it to stop on the minimal failing example only, then
    set the breakpoints you need in the test. `name` is the test's
    location, for a conditional breakpoint. In LLDB (`mojo debug`):
    `breakpoint set -r before_minimal_test_case`."""
    keep(name)


def run_test[
    F: def(mut ConjectureData) raises
](var test_fn: F, settings: Settings, name: String) raises -> RunReport:
    """Run a test function under the engine: generate, shrink, and replay
    the shrunk failures. Returns the report without raising for failures
    (`given` turns failures into errors)."""
    var runner = ConjectureRunner(TestFunction(test_fn^), settings)
    var report = RunReport()
    report.seed = runner.seed
    if not settings.forks():
        runner.crash_flag = crash_hint(name, runner.seed)
    if settings.reproduce:
        # Replay exactly one example; no search, no shrinking.
        var choices = decode_blob(settings.reproduce.value())
        var n_choices = len(choices)
        var data = runner.new_data(choices^, max_choices=n_choices)
        data.is_final = True
        before_minimal_test_case(name)
        var msg = runner.execute(data)
        if data.status != Status.INTERESTING:
            raise Error(
                String(
                    "DidNotReproduce: the example given with reproduce= did",
                    " not fail (",
                    data.status,
                    "). The test or its strategies may have changed since",
                    " the blob was printed.",
                )
            )
        report.failures.append(Result(data.as_result()))
        report.errors.append(msg)
        report.calls = 1
        return report^
    runner.run()
    if settings.verbosity >= Verbosity.verbose:
        print(
            String(
                "proptest: ",
                name,
                ": ",
                runner.valid_count,
                " valid, ",
                runner.invalid_count,
                " invalid, ",
                runner.overrun_count,
                " overrun examples in ",
                runner.call_count,
                " calls (seed ",
                runner.seed,
                ")",
            )
        )
    # Pareto optimization (Hypothesis runs it at the end of the target
    # phase): shrink each member of the front, from the most complex down,
    # keeping only shrinks that dominate it.
    if (
        settings.phases.target
        and runner.front
        and len(runner.best_targets) > 0
        and len(runner.interesting) == 0
    ):
        var seen = Set[List[ChoiceValue]]()
        var i = len(runner.front.value()) - 1
        # Unlike Hypothesis, bound the work: the front can hold hundreds of
        # members when targets compete, and each shrink costs many calls.
        var call_limit = runner.call_count + 10 * settings.max_examples
        while (
            i >= 0
            and len(runner.interesting) == 0
            and runner.call_count < call_limit
        ):
            var n = len(runner.front.value())
            if n == 0:
                break
            i = min(i, n - 1)
            var target = runner.front.value().front[i]
            if target[].choices() in seen:
                i -= 1
                continue
            if settings.verbosity >= Verbosity.debug:
                print("  pareto: shrinking member", i, "of", n)
            var sh = Shrinker(runner^, target, pareto=True)
            sh.call_limit = call_limit
            sh.shrink()
            seen.add(sh.target[].choices())
            runner = sh^.release()
            # resume at the largest member simpler than the old target
            i = runner.front.value().bisect_left(target)
    shrink_and_replay(runner, report, settings, name)
    return report^


def shrink_and_replay(
    mut runner: ConjectureRunner,
    mut report: RunReport,
    settings: Settings,
    name: String,
) raises:
    """Shrink the failures `runner` found, replay each shrunk failure for
    the report, and fill in `report`. Used by `run_test` and by the fuzz
    loop (`FuzzTarget.fuzz`)."""
    if (
        settings.verbosity >= Verbosity.verbose
        and runner.first_bug_found_at >= 0
    ):
        print(
            String(
                "proptest: first failure at call ",
                runner.first_bug_found_at,
                "; shrinking",
            )
        )
    # notes for the report: shrinking stopped at max_shrinks, by origin
    var shrink_notes = Dict[String, String]()
    # and a with_shrinker function raised, by origin
    var shrink_function_notes = Dict[String, String]()
    if settings.phases.shrink:
        # one time limit for shrinking all the failures, as in Hypothesis
        runner.finish_shrinking_ns = (
            perf_counter_ns() + MAX_SHRINKING_SECONDS * 1_000_000_000
        )
        if not settings.report_multiple_bugs:
            # shrink the smallest failure (as Hypothesis does), letting it
            # turn into a smaller failure of another bug
            var smallest = 0
            for i in range(1, len(runner.origins)):
                if sort_key_less(
                    runner.interesting[runner.origins[i]][].nodes,
                    runner.interesting[runner.origins[smallest]][].nodes,
                ):
                    smallest = i
            if smallest > 0:
                runner.origins.swap_elements(0, smallest)
        var k = 0
        while k < len(runner.origins):
            var origin = runner.origins[k]
            var target = runner.interesting[origin]
            var sh = Shrinker(runner^, target)
            sh.any_origin = not settings.report_multiple_bugs
            var hit_max_shrinks = False
            var shrink_function_error = String()
            try:
                # an exact replay from the database was shrunk by an
                # earlier run; explain it again, so the report is the same
                if not sh.runner.reused_exact:
                    sh.shrink()
                    if settings.verbosity >= Verbosity.debug:
                        sh.report_pass_statistics()
                    sh.any_origin = False
                    sh.shrink_values()
                    hit_max_shrinks = sh.hit_max_shrinks
                    shrink_function_error = sh.shrink_function_error
                # explain the bug the shrinking ended on
                sh.any_origin = False
                if sh.origin != origin:
                    # report it first (the runner recorded it when found)
                    for j in range(len(sh.runner.origins)):
                        if sh.runner.origins[j] == sh.origin:
                            sh.runner.origins.swap_elements(k, j)
                            break
                    origin = sh.origin
                if settings.phases.explain:
                    sh.max_stall = 1 << 60
                    sh.explain()
            except e:
                runner = sh^.release()
                raise e^
            var best = sh.target
            var comments = sh.arg_comments.copy()
            var explain_note = sh.explain_note
            var value_shrunk = sh.took_value_steps()
            report.shrinks += sh.shrinks
            runner = sh^.release()
            if hit_max_shrinks:
                # as Hypothesis's ExitReason.max_shrinks
                runner.exit_reason = String(
                    "shrunk example ", settings.max_shrinks, " times"
                )
                shrink_notes[origin] = String(
                    "Shrinking stopped after ",
                    settings.max_shrinks,
                    " shrinks (Settings.max_shrinks), so this example may",
                    " not be minimal. With the example database on,",
                    " rerunning the test resumes shrinking from it.",
                )
            if shrink_function_error.byte_length() > 0:
                shrink_function_notes[origin] = String(
                    "The with_shrinker function raised while shrinking",
                    " this example, so that step was not taken: ",
                    shrink_function_error,
                )
            if len(comments) > 0:
                runner.arg_comments[origin] = comments^
                if explain_note.byte_length() > 0:
                    runner.explain_notes[origin] = explain_note
            # shrinking may have found a simpler example with this origin
            # (but comments from explain only apply to the shrink target)
            # (and a value-level shrink sorts above the integrated one)
            if origin in runner.arg_comments or value_shrunk:
                runner.interesting[origin] = best
            elif origin in runner.interesting:
                var cur = runner.interesting[origin]
                if sort_key_less(best[].nodes, cur[].nodes):
                    runner.interesting[origin] = best
            if not settings.report_multiple_bugs:
                break
            k += 1
        runner.finish_shrinking_ns = -1
        if runner.shrink_time_exceeded:
            print(
                String(
                    "proptest: warning: ",
                    name,
                    ": shrinking took more than ",
                    MAX_SHRINKING_SECONDS,
                    " seconds and stopped, so the example reported may",
                    " not be minimal. With the example database on,",
                    " rerunning the test resumes shrinking from it.",
                )
            )
    runner.check_flaky()
    # Keep only the final failures in the database.
    var finals = List[List[ChoiceValue]]()
    for k in range(len(runner.origins)):
        finals.append(runner.interesting[runner.origins[k]][].choices())
    runner.prune_saved(finals)
    # Replay each shrunk failure, collecting what it prints.
    for k in range(len(runner.origins)):
        if not settings.report_multiple_bugs and k > 0:
            break
        var origin = runner.origins[k]
        var final_result = runner.interesting[origin]
        var choices = final_result[].choices()
        if (
            settings.phases.shrink
            and not runner.shrink_time_exceeded
            and origin not in shrink_notes
        ):
            runner.save_shrunk(choices)
        elif runner.db and runner.db_key.byte_length() > 0:
            runner.db.value().save(runner.db_key, choices)
        var data = runner.new_data(choices.copy())
        data.is_final = True
        if origin in runner.arg_comments:
            data.arg_comments = runner.arg_comments[origin].copy()
        before_minimal_test_case(name)
        var msg = runner.execute(data)
        if origin in runner.explain_notes:
            data.notes.append(String("# ", runner.explain_notes[origin]))
        if origin in shrink_notes:
            data.notes.append(String("# ", shrink_notes[origin]))
        if origin in shrink_function_notes:
            data.notes.append(String("# ", shrink_function_notes[origin]))
        var r = Result(data.as_result())
        if r[].status != Status.INTERESTING and runner.interesting_errors[
            origin
        ].startswith("DeadlineExceeded"):
            msg = String(
                "Flaky: unreliable test timings! On an earlier run, ",
                runner.interesting_errors[origin],
                " But on the final replay it did not exceed the deadline. If",
                " you expect this variability in timing, set deadline=None.",
            )
        elif r[].status != Status.INTERESTING:
            msg = String(
                "Flaky: the falsifying example did not fail when replayed",
                " (the test may depend on state outside its inputs).",
                " Original error: ",
                runner.interesting_errors[origin],
            )
        elif r[].interesting_origin != origin:
            # e.g. a use after free, whose effect depends on the heap
            msg += String(
                "\nFlaky: this example failed differently when it was",
                " found, so it may not have been shrunk (the test may have",
                " undefined behavior, or depend on state outside its",
                " inputs). Original error: ",
                runner.interesting_errors[origin],
            )
        report.failures.append(r)
        report.errors.append(msg)
    report.valid = runner.valid_count
    report.invalid = runner.invalid_count
    report.overrun = runner.overrun_count
    report.calls = runner.call_count
    report.exit_reason = runner.exit_reason
    _report_statistics(
        report, runner.stats, runner.coverage_verdict, name, settings
    )


def _exit_reason_text(reason: String, settings: Settings) -> String:
    """`reason` as Hypothesis's statistics put it ("Stopped because
    settings.max_examples=100")."""
    if reason == "max_examples":
        return String("Settings.max_examples=", settings.max_examples)
    return reason


def _report_statistics(
    mut report: RunReport,
    stats: Statistics,
    verdict: Int,
    name: String,
    settings: Settings,
) raises:
    """Attach the statistics to the report, print them if asked, and
    judge the coverage requirements."""
    report.statistics = stats.copy()
    if settings.show_statistics or settings.verbosity >= Verbosity.verbose:
        print(String("proptest statistics for ", name, ":\n", stats), end="")
        if report.exit_reason.byte_length() > 0:
            print(
                String(
                    "  - Stopped because ",
                    _exit_reason_text(report.exit_reason, settings),
                )
            )
    if len(stats.cover_order) == 0 or len(report.failures) > 0:
        return
    if settings.check_coverage:
        var conf = settings.check_coverage.value()
        var lines: List[String]
        if verdict == COVERAGE_SUFFICIENT:
            return
        elif verdict == COVERAGE_INSUFFICIENT:
            lines = stats.under_covered(1.0)
        else:
            # undecided after COVERAGE_MAX_EXAMPLES (or the search space
            # ran out): the observed share decides
            lines = stats.under_covered(conf.tolerance)
        if len(lines) > 0:
            report.coverage_error = String(
                "Insufficient coverage (",
                name,
                "):\n    ",
                "\n    ".join(lines),
            )
    elif settings.verbosity >= Verbosity.normal:
        for line in stats.under_covered(1.0):
            print(String("proptest: ", name, ": ", line))


def _failure_message(
    report: RunReport, name: String, settings: Settings
) -> String:
    var out = String()
    var n = len(report.failures)
    if n > 1:
        out += String("proptest found ", n, " distinct failures.\n")
    for k in range(n):
        ref r = report.failures[k][]
        if n > 1:
            out += String("\n--- Failure ", k + 1, " of ", n, " ---\n")
        out += String("Falsifying example (", name, "):\n")
        for note in r.notes:
            out += String("    ", note, "\n")
        if settings.print_blob or settings.verbosity >= Verbosity.verbose:
            out += String(
                "    To reproduce this example, run the test with",
                ' Settings(reproduce="',
                encode_blob(r.choices()),
                '")\n',
            )
        out += report.errors[k]
        if k + 1 < n:
            out += "\n"
    return out^


def _log_given(mut data: ConjectureData, args: List[String]):
    """In a forked final replay, log the arguments before the test runs:
    if it crashes, `_note_given` never runs."""
    if not data.fork_log:
        return
    var line = String("given(")
    for i in range(len(args)):
        if i > 0:
            line += ", "
        line += args[i]
    data.log_note(line + ")")


def _note_given(
    mut data: ConjectureData, var args: List[String], *, at: Int = -1
):
    """Record the falsifying arguments of a `given` test, with any
    explain-phase comments (Hypothesis's "or any other generated value").
    With `at >= 0`, the lines go at that position in the notes (arguments
    are formatted after the test runs, so that generated functions can
    show the calls made, but are reported before the test's own notes)."""
    var lines = List[String]()
    if len(data.arg_comments) == 0:
        var line = String("given(")
        for i in range(len(args)):
            if i > 0:
                line += ", "
            line += args[i]
        lines.append(line + ")")
    else:
        lines.append("given(")
        for i in range(len(args)):
            lines.append(String("    ", args[i], ",", data.arg_comment(i)))
        lines.append(")")
    if at < 0 or at >= len(data.notes):
        data.notes.extend(lines^)
        return
    var notes = List[String]()
    for i in range(at):
        notes.append(data.notes[i])
    notes.extend(lines^)
    for i in range(at, len(data.notes)):
        notes.append(data.notes[i])
    data.notes = notes^


def _check_deadline(
    data: ConjectureData, start_ns: Int, deadline_ns: Int
) raises:
    """Raise `DeadlineExceeded` if the test body took too long. As in
    Hypothesis, the deadline gets 25% grace except on the final replay, so
    that a failure reported for a deadline reproduces reliably."""
    if deadline_ns < 0:
        return
    var runtime = perf_counter_ns() - start_ns
    var limit = deadline_ns if data.is_final else (deadline_ns // 4) * 5
    if runtime >= limit:
        raise Error(
            String(
                "DeadlineExceeded: Test took ",
                Float64(runtime) / 1e6,
                "ms, which exceeds the deadline of ",
                Float64(deadline_ns) / 1e6,
                "ms. If this is expected, set deadline=None or a larger",
                " deadline in the test's Settings.",
            )
        )


def _raise_failures(report: RunReport, name: String, settings: Settings) raises:
    if len(report.failures) > 0:
        raise Error(_failure_message(report, name, settings))
    if report.coverage_error.byte_length() > 0:
        raise Error(report.coverage_error)


# ===----------------------------------------------------------------------=== #
# given
# ===----------------------------------------------------------------------=== #


@always_inline
def given[
    S1: Strategy, //, T: def(S1.Value) raises
](
    s1: S1,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check that `test(x)` passes for values `x` drawn from `s1`.

    Raises an `Error` describing the minimal failing example if it does not.
    """
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {s1, test, deadline}:
        var a = data.draw(s1)
        var mark = len(data.notes)
        if data.is_final:
            _log_given(data, [format_value(a)])
        var start = perf_counter_ns()
        try:
            test(a)
        finally:
            if data.is_final:
                _note_given(data, [format_value(a)], at=mark)
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def given[
    S1: Strategy, S2: Strategy, //, T: def(S1.Value, S2.Value) raises
](
    s1: S1,
    s2: S2,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check that `test(a, b)` passes for `a` from `s1` and `b` from `s2`."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {s1, s2, test, deadline}:
        var a = data.draw(s1)
        var b = data.draw(s2)
        var mark = len(data.notes)
        if data.is_final:
            _log_given(data, [format_value(a), format_value(b)])
        var start = perf_counter_ns()
        try:
            test(a, b)
        finally:
            if data.is_final:
                _note_given(data, [format_value(a), format_value(b)], at=mark)
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def given[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value) raises,
](
    s1: S1,
    s2: S2,
    s3: S3,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check `test(a, b, c)` for values drawn from three strategies."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {s1, s2, s3, test, deadline}:
        var a = data.draw(s1)
        var b = data.draw(s2)
        var c = data.draw(s3)
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data, [format_value(a), format_value(b), format_value(c)]
            )
        var start = perf_counter_ns()
        try:
            test(a, b, c)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [format_value(a), format_value(b), format_value(c)],
                    at=mark,
                )
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def given[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    S4: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value, S4.Value) raises,
](
    s1: S1,
    s2: S2,
    s3: S3,
    s4: S4,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check `test(a, b, c, d)` for values drawn from four strategies."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(
        mut data: ConjectureData,
    ) raises {s1, s2, s3, s4, test, deadline}:
        var a = data.draw(s1)
        var b = data.draw(s2)
        var c = data.draw(s3)
        var d = data.draw(s4)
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
        var start = perf_counter_ns()
        try:
            test(a, b, c, d)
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
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def given[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    S4: Strategy,
    S5: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value, S4.Value, S5.Value) raises,
](
    s1: S1,
    s2: S2,
    s3: S3,
    s4: S4,
    s5: S5,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check `test` for values drawn from 5 strategies."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(
        mut data: ConjectureData,
    ) raises {s1, s2, s3, s4, s5, test, deadline}:
        var a1 = data.draw(s1)
        var a2 = data.draw(s2)
        var a3 = data.draw(s3)
        var a4 = data.draw(s4)
        var a5 = data.draw(s5)
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data,
                [
                    format_value(a1),
                    format_value(a2),
                    format_value(a3),
                    format_value(a4),
                    format_value(a5),
                ],
            )
        var start = perf_counter_ns()
        try:
            test(a1, a2, a3, a4, a5)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [
                        format_value(a1),
                        format_value(a2),
                        format_value(a3),
                        format_value(a4),
                        format_value(a5),
                    ],
                    at=mark,
                )
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def given[
    S1: Strategy,
    S2: Strategy,
    S3: Strategy,
    S4: Strategy,
    S5: Strategy,
    S6: Strategy,
    //,
    T: def(S1.Value, S2.Value, S3.Value, S4.Value, S5.Value, S6.Value) raises,
](
    s1: S1,
    s2: S2,
    s3: S3,
    s4: S4,
    s5: S5,
    s6: S6,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check `test` for values drawn from 6 strategies."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(
        mut data: ConjectureData,
    ) raises {s1, s2, s3, s4, s5, s6, test, deadline}:
        var a1 = data.draw(s1)
        var a2 = data.draw(s2)
        var a3 = data.draw(s3)
        var a4 = data.draw(s4)
        var a5 = data.draw(s5)
        var a6 = data.draw(s6)
        var mark = len(data.notes)
        if data.is_final:
            _log_given(
                data,
                [
                    format_value(a1),
                    format_value(a2),
                    format_value(a3),
                    format_value(a4),
                    format_value(a5),
                    format_value(a6),
                ],
            )
        var start = perf_counter_ns()
        try:
            test(a1, a2, a3, a4, a5, a6)
        finally:
            if data.is_final:
                _note_given(
                    data,
                    [
                        format_value(a1),
                        format_value(a2),
                        format_value(a3),
                        format_value(a4),
                        format_value(a5),
                        format_value(a6),
                    ],
                    at=mark,
                )
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def given_data[
    T: def(mut ConjectureData) raises
](
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check a test that draws its own data interactively.

    This is Hypothesis's `@given(st.data())`:

    ```mojo
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers()), "xs")
        var i = data.draw(integers(0, max(len(xs) - 1, 0)), "index")
        ...
    given_data(prop)
    ```

    `data` also offers `note(msg)`, `event(msg)` and `target(score, label)`.
    """
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {test, deadline}:
        data.report_draws = True
        var start = perf_counter_ns()
        var drawn_before = data.draw_time_ns
        test(data)
        # time spent drawing data doesn't count against the deadline
        _check_deadline(
            data, start + (data.draw_time_ns - drawn_before), deadline
        )

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


@always_inline
def check_examples[
    V: Drawable, //, T: def(V) raises
](
    examples: List[V],
    test: T,
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Run `test` on explicit examples (Hypothesis's `@example`), reporting
    the first that fails."""
    var loc = location.value() if location else call_location()
    for i in range(len(examples)):
        try:
            test(examples[i])
        except e:
            raise Error(
                String(
                    "Falsifying explicit example (",
                    loc,
                    "):\n    example(",
                    format_value(examples[i]),
                    ")\n",
                    e,
                )
            )


# ===----------------------------------------------------------------------=== #
# check: strategies from the property's parameter types
# ===----------------------------------------------------------------------=== #

comptime _RETURNED_FALSE = "check: the property returned False"


trait Testable(Deinitable):
    """A result type for properties passed to `check`, besides `Bool`
    (quickcheck's `Testable`). `Outcome` implements it."""

    def check_result(self) raises:
        """Raise if this result is a failure, or reject the test case if
        it is a discard."""
        ...


struct Outcome(Copyable, Testable, Writable):
    """The result of a property that can also discard its input
    (quickcheck's `TestResult`).

    For example:

    ```mojo
    def prop(a: Int, b: Int) -> Outcome:
        if b == 0:
            return Outcome.discard()
        if (a // b) * b + a % b != a:
            return Outcome.fail("division identity")
        return Outcome.passed()
    check(prop)
    ```
    """

    comptime _PASS = 0
    comptime _DISCARD = 1
    comptime _FAIL = 2
    var kind: Int
    var message: String

    def __init__(out self, kind: Int, message: String):
        self.kind = kind
        self.message = message

    @staticmethod
    def passed() -> Self:
        """The property held."""
        return Self(Self._PASS, "")

    @staticmethod
    def discard() -> Self:
        """The input doesn't count (like `assume(False)`)."""
        return Self(Self._DISCARD, "")

    @staticmethod
    def fail(message: String) -> Self:
        """The property failed; `message` goes in the report."""
        return Self(Self._FAIL, message)

    @staticmethod
    def of(condition: Bool, message: String = "") -> Self:
        """`passed()` if `condition` holds, otherwise `fail(message)`."""
        return Self.passed() if condition else Self.fail(message)

    def is_failure(self) -> Bool:
        return self.kind == Self._FAIL

    def check_result(self) raises:
        if self.kind == Self._DISCARD:
            assume(False)
        elif self.kind == Self._FAIL:
            raise Error(
                String("check: ", self.message) if self.message.byte_length()
                > 0 else _RETURNED_FALSE
            )

    def write_to(self, mut writer: Some[Writer]):
        if self.kind == Self._PASS:
            writer.write("Outcome.passed()")
        elif self.kind == Self._DISCARD:
            writer.write("Outcome.discard()")
        else:
            writer.write("Outcome.fail(", repr(self.message), ")")


@always_inline
def check[
    A: Drawable, //, P: def(A) raises
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Check that `f` passes for values of its parameter types.

    Each argument is drawn with `from_type` (quickcheck's `Testable`):

    ```mojo
    def prop(xs: List[Int], n: UInt8) raises:
        ...
    check(prop)
    ```
    """
    var loc = location.value() if location else call_location()
    given(from_type[A](), f, settings, location=loc)


@always_inline
def check[
    A: Drawable, //, P: def(A) raises -> Bool
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a property that returns False on failure."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A) raises {f}:
        if not f(x1):
            raise Error(_RETURNED_FALSE)

    given(from_type[A](), wrapped, settings, location=loc)


@always_inline
def check[
    A: Drawable, R: Testable, //, P: def(A) raises -> R
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a property that returns an `Outcome` (pass, discard,
    or fail with a message)."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A) raises {f}:
        f(x1).check_result()

    given(from_type[A](), wrapped, settings, location=loc)


@always_inline
def check[
    A: Drawable, B: Drawable, //, P: def(A, B) raises
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 2-argument property."""
    var loc = location.value() if location else call_location()
    given(from_type[A](), from_type[B](), f, settings, location=loc)


@always_inline
def check[
    A: Drawable, B: Drawable, //, P: def(A, B) raises -> Bool
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 2-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B) raises {f}:
        if not f(x1, x2):
            raise Error(_RETURNED_FALSE)

    given(from_type[A](), from_type[B](), wrapped, settings, location=loc)


@always_inline
def check[
    A: Drawable, B: Drawable, R: Testable, //, P: def(A, B) raises -> R
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 2-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B) raises {f}:
        f(x1, x2).check_result()

    given(from_type[A](), from_type[B](), wrapped, settings, location=loc)


@always_inline
def check[
    A: Drawable, B: Drawable, C: Drawable, //, P: def(A, B, C) raises
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 3-argument property."""
    var loc = location.value() if location else call_location()
    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        f,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    //,
    P: def(A, B, C) raises -> Bool,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 3-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C) raises {f}:
        if not f(x1, x2, x3):
            raise Error(_RETURNED_FALSE)

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    R: Testable,
    //,
    P: def(A, B, C) raises -> R,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 3-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C) raises {f}:
        f(x1, x2, x3).check_result()

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    //,
    P: def(A, B, C, D) raises,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 4-argument property."""
    var loc = location.value() if location else call_location()
    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        f,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    //,
    P: def(A, B, C, D) raises -> Bool,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 4-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C, x4: D) raises {f}:
        if not f(x1, x2, x3, x4):
            raise Error(_RETURNED_FALSE)

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    R: Testable,
    //,
    P: def(A, B, C, D) raises -> R,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 4-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C, x4: D) raises {f}:
        f(x1, x2, x3, x4).check_result()

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    E: Drawable,
    //,
    P: def(A, B, C, D, E) raises,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 5-argument property."""
    var loc = location.value() if location else call_location()
    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        from_type[E](),
        f,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    E: Drawable,
    //,
    P: def(A, B, C, D, E) raises -> Bool,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 5-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C, x4: D, x5: E) raises {f}:
        if not f(x1, x2, x3, x4, x5):
            raise Error(_RETURNED_FALSE)

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        from_type[E](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    E: Drawable,
    R: Testable,
    //,
    P: def(A, B, C, D, E) raises -> R,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 5-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C, x4: D, x5: E) raises {f}:
        f(x1, x2, x3, x4, x5).check_result()

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        from_type[E](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    E: Drawable,
    F: Drawable,
    //,
    P: def(A, B, C, D, E, F) raises,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 6-argument property."""
    var loc = location.value() if location else call_location()
    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        from_type[E](),
        from_type[F](),
        f,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    E: Drawable,
    F: Drawable,
    //,
    P: def(A, B, C, D, E, F) raises -> Bool,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 6-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C, x4: D, x5: E, x6: F) raises {f}:
        if not f(x1, x2, x3, x4, x5, x6):
            raise Error(_RETURNED_FALSE)

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        from_type[E](),
        from_type[F](),
        wrapped,
        settings,
        location=loc,
    )


@always_inline
def check[
    A: Drawable,
    B: Drawable,
    C: Drawable,
    D: Drawable,
    E: Drawable,
    F: Drawable,
    R: Testable,
    //,
    P: def(A, B, C, D, E, F) raises -> R,
](
    f: P,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """`check` for a 6-argument property returning `Bool`."""
    var loc = location.value() if location else call_location()

    def wrapped(x1: A, x2: B, x3: C, x4: D, x5: E, x6: F) raises {f}:
        f(x1, x2, x3, x4, x5, x6).check_result()

    given(
        from_type[A](),
        from_type[B](),
        from_type[C](),
        from_type[D](),
        from_type[E](),
        from_type[F](),
        wrapped,
        settings,
        location=loc,
    )


# ===----------------------------------------------------------------------=== #
# find / example
# ===----------------------------------------------------------------------=== #

comptime _FOUND = "At proptest.find: Found"


def expect_failure[F: def() raises](test: F) raises -> String:
    """Run `test` (a `given`, `check` or state machine test, for example)
    and return the report of the failure it should find; raise if it
    passes (QuickCheck's `expectFailure`). For negative controls: checks
    that a property, or the generators behind it, can find the bug they
    are meant to.

    ```mojo
    def buggy(xs: List[Int]) -> Bool:
        return len(xs) < 3
    var report = expect_failure(lambda () raises {buggy}: check(buggy))
    ```

    Errors that aren't failures of the property (a failed health check,
    an invalid argument) are re-raised."""
    try:
        test()
    except e:
        var msg = String(e)
        if (
            msg.startswith("Falsifying example")
            or msg.startswith("proptest found ")
            or msg.startswith("Insufficient coverage")
        ):
            return msg^
        raise e^
    raise Error("expect_failure: the property passed, but should have failed")


struct PropertyResult[T: Drawable](Movable):
    """The outcome of `run_property`: what `given` would have raised,
    as data."""

    var report: RunReport
    """Counts, statistics and the raw failures of the run."""
    var counterexample: Optional[Self.T]
    """The shrunk failing value (of the first failure), if any."""
    var message: String
    """The report `given` would have raised (empty if the run passed)."""
    var blob: String
    """`Settings(reproduce=...)` replays the counterexample."""

    def __init__(out self, var report: RunReport):
        self.report = report^
        self.counterexample = None
        self.message = String()
        self.blob = String()

    def passed(self) -> Bool:
        return self.message.byte_length() == 0


@always_inline
def run_property[
    S: Strategy, //, T: def(S.Value) raises
](
    strategy: S,
    test: T,
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises -> PropertyResult[S.Value]:
    """Run `given(strategy, test)` and return what happened instead of
    raising (QuickCheck's `quickCheckResult`): pass or fail, the typed,
    shrunk counterexample, the report and a reproduce blob, along with
    the run's counts and statistics. Use `tuples(...)` for several
    arguments."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {strategy, test, deadline}:
        var a = data.draw(strategy)
        var mark = len(data.notes)
        if data.is_final:
            _log_given(data, [format_value(a)])
        var start = perf_counter_ns()
        try:
            test(a)
        finally:
            if data.is_final:
                _note_given(data, [format_value(a)], at=mark)
        _check_deadline(data, start, deadline)

    var report = run_test(run_one, s, String(loc))
    var result = PropertyResult[S.Value](report.copy())
    if len(report.failures) > 0:
        result.message = _failure_message(report, String(loc), s)
        var choices = report.failures[0][].choices()
        result.blob = encode_blob(choices)
        var data = ConjectureData(
            choices^,
            Provider(Random(0), ArcPointer(Constants())),
            max_length=s.max_length(),
        )
        result.counterexample = data.draw(strategy)
    elif report.coverage_error.byte_length() > 0:
        result.message = report.coverage_error
    return result^


def _shrinker_fail(loc: SourceLocation, kind: String, msg: String) raises:
    """Fail a `check_shrinker` check at the caller's `check_shrinker` call,
    each kind of check with its own origin."""
    raise Error(loc.prefix(String(kind, ": ", msg)))


@always_inline
def check_shrinker[
    S: Strategy,
    //,
    F: def(S.Value) raises -> List[S.Value],
    V: def(S.Value) raises -> Bool,
](
    strategy: S,
    shrink: F,
    valid: V,
    settings: Settings = Settings(),
    *,
    candidates: Int = 64,
    max_steps: Int = 1000,
    location: Optional[SourceLocation] = None,
) raises where conforms_to(S.Value, Copyable) and conforms_to(
    S.Value, Equatable
):
    """Check a shrink function for `with_shrinker(strategy, shrink)` before
    trusting it (after Ephyra's `check_shrinker`). For values from
    `strategy`, it checks that:

    - `valid` accepts the value;
    - each of the first `candidates` candidates from `shrink` differs
      from the value, and `valid` accepts it;
    - taking the first candidate, again and again, ends (in no
      candidates) within `max_steps` steps, without going round in a
      cycle, and `valid` accepts every value on the way.

    `valid` says which values the test can run on. If the test rejects
    some of `strategy`'s values with `assume`, check
    `filter(strategy, valid)`.

    Raises as `given` does, with the simplest value that breaks a rule.
    That value is shrunk through `strategy`'s choices, never with
    `shrink`, so it is one `strategy` makes. An error that `shrink` or
    `valid` raises is reported the same way.
    """
    var loc = location.value() if location else call_location()

    def prop(v: S.Value) raises {shrink, valid, candidates, max_steps, loc}:
        if not valid(v):
            _shrinker_fail(
                loc, "InvalidValue", "`valid` rejects a value the strategy made"
            )
        var cs = shrink(v)
        for i in range(min(len(cs), candidates)):
            if cs[i] == v:
                _shrinker_fail(
                    loc,
                    "CandidateEqualsInput",
                    String("shrink candidate ", i, " equals its input"),
                )
            if not valid(cs[i]):
                _shrinker_fail(
                    loc,
                    "InvalidCandidate",
                    String(
                        "`valid` rejects shrink candidate ",
                        i,
                        ": ",
                        format_value(cs[i]),
                    ),
                )
        # the chain of first candidates, with Brent's cycle detection
        var cur = v.copy()
        var mark = v.copy()  # compared with each later value
        var power = 1
        var since_mark = 0
        for step in range(1, max_steps + 1):
            var next = shrink(cur)
            if len(next) == 0:
                return
            cur = next[0].copy()
            if not valid(cur):
                _shrinker_fail(
                    loc,
                    "InvalidCandidate",
                    String(
                        "`valid` rejects the first candidate at step ",
                        step,
                        " of taking first candidates: ",
                        format_value(cur),
                    ),
                )
            since_mark += 1
            if cur == mark:
                _shrinker_fail(
                    loc,
                    "ShrinkCycle",
                    String(
                        "taking first candidates goes round in a cycle of ",
                        since_mark,
                        " steps, back to ",
                        format_value(cur),
                    ),
                )
            if since_mark == power:
                mark = cur.copy()
                power *= 2
                since_mark = 0
        _shrinker_fail(
            loc,
            "ShrinkNeverEnds",
            String(
                "taking first candidates doesn't end within ",
                max_steps,
                " steps (max_steps); the last value was ",
                format_value(cur),
            ),
        )

    given(strategy, prop, settings, location=loc)


@always_inline
def find[
    S: Strategy, //, P: def(S.Value) raises -> Bool
](
    strategy: S,
    condition: P,
    settings: Settings = Settings(max_examples=2000, database=None),
    *,
    location: Optional[SourceLocation] = None,
) raises -> S.Value:
    """The simplest value from `strategy` satisfying `condition`, found by
    searching and then shrinking. Raises `NoSuchExample` if none is found.
    """
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    s.report_multiple_bugs = False
    s.suppress_health_check = [
        HealthCheck.filter_too_much,
        HealthCheck.data_too_large,
        HealthCheck.large_base_example,
        HealthCheck.too_slow,
    ]

    def run_one(mut data: ConjectureData) raises {strategy, condition}:
        var v = data.draw(strategy)
        if condition(v):
            raise Error(_FOUND)

    var report = run_test(run_one, s, String(loc))
    if len(report.failures) == 0:
        raise Error(
            String(
                "NoSuchExample: no example satisfying the condition (", loc, ")"
            )
        )
    var data = ConjectureData(
        report.failures[0][].choices(),
        Provider(Random(0), ArcPointer(Constants())),
        max_length=s.max_length(),
    )
    return data.draw(strategy)


def example[
    S: Strategy
](strategy: S, seed: Optional[UInt64] = None) raises -> S.Value:
    """One random value from `strategy` (Hypothesis's `strategy.example()`),
    for exploring strategies interactively, not for use in tests."""
    var r = Random(seed.value()) if seed else Random.from_time()
    for _ in range(1000):
        var data = ConjectureData(
            List[ChoiceValue](),
            Provider(Random(r.next_u64()), ArcPointer(Constants())),
        )
        try:
            return data.draw(strategy)
        except e:
            if data.status == Status.VALID and not data.frozen:
                raise e^
    raise Error("Unsatisfiable: could not generate an example")
