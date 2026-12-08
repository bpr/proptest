# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""ETNA-style benchmarks for proptest (after "Etna: An Evaluation Platform
for Property-Based Testing", Shi et al., ICFP 2023).

A workload is an implementation with mutants (bugs inserted on purpose)
and properties; a task is a mutant with a property that it breaks. Each
strategy runs each task `TRIALS` times with different seeds, each trial
for at most `BUDGET` seconds, and reports how long it took to find the
bug and in how many test cases. As in ETNA's bucket charts, a task counts
as solved within 0.1, 1 or 10 seconds or the budget when every trial
found the bug, by the mean time; otherwise it's unsolved.

    pixi run etna check [WORKLOAD|all]
    pixi run etna run [WORKLOAD|all] [STRATEGY|all] [TRIALS] [BUDGET] [FIRST_SEED]

`check` runs each property on its witness: it must fail with the task's
mutant and hold (or be discarded) without one. The workloads are `bst`,
`rbt` and `stlc`; the strategies:

- `bespoke`: valid inputs by construction, generated afresh each time;
- `typed`: any value of the type, invalid ones rejected with `assume`;
- `bespoke-fuzz`, `typed-fuzz`: the same generators under the fuzz loop
  (`FuzzTarget.fuzz`).

Defaults: `run all all 10 10 1`. ETNA's budget is 60 seconds.
"""

from std.sys import argv
from std.time import perf_counter_ns

from proptest import (
    ConjectureData,
    Settings,
    Phases,
    Verbosity,
    HealthCheck,
    assume,
    run_test,
    fuzz_target_data,
)
from workload import Task, Workload, GEN_BESPOKE, GEN_TYPED
from bst import Bst
from rbt import Rbt
from stlc import Stlc

comptime FOUND = "etna: the property failed"
comptime ROUND = 1000
"""Test cases per run of the engine: the budget is checked between runs."""


def strategy_names() -> List[String]:
    return ["bespoke", "typed", "bespoke-fuzz", "typed-fuzz"]


def settings(seed: UInt64) -> Settings:
    return Settings(
        max_examples=ROUND,
        seed=seed,
        database=None,
        phases=Phases(
            explicit=False,
            reuse=False,
            target=False,
            shrink=False,
            explain=False,
        ),
        verbosity=Verbosity.quiet,
        report_multiple_bugs=False,
        suppress_health_check=[
            HealthCheck.filter_too_much,
            HealthCheck.data_too_large,
            HealthCheck.large_base_example,
            HealthCheck.too_slow,
        ],
        deadline=None,
    )


@fieldwise_init
struct Trial(Copyable):
    var found: Bool
    var seconds: Float64
    var tests: Int


def run_trial[
    W: Workload
](task: Task, strategy: Int, seed: UInt64, budget: Float64) raises -> Trial:
    var generator = GEN_BESPOKE if strategy % 2 == 0 else GEN_TYPED
    var fuzz = strategy >= 2
    var p = task.property
    var m = task.mutant
    var start = perf_counter_ns()
    var deadline = start + Int(budget * 1e9)
    var calls = 0
    var found = False
    var restart = 0
    while not found and perf_counter_ns() < deadline:

        def test(mut data: ConjectureData) raises {p, m, generator, mut calls}:
            calls += 1
            var args = W.draw(generator, p, data)
            var r = W.check(p, m, args)
            if not r:
                assume(False)
            if not r.value():
                raise Error(FOUND)

        # The budget is checked between runs, never inside the test, whose
        # outcome must depend only on its choices. A run can also end
        # without a failure (too many invalid test cases, or nothing left
        # to generate); either way the next starts with the next seed.
        var s = settings(seed * 1_000_003 + UInt64(restart))
        restart += 1
        if fuzz:
            var target = fuzz_target_data(test, s)
            try:
                _ = target.fuzz(
                    seconds=Float64(deadline - perf_counter_ns()) / 1e9
                )
            except e:
                if FOUND not in String(e):
                    raise e^
                found = True
        else:
            var report = run_test(test, s, "etna")
            for e in report.errors:
                if FOUND not in e:
                    raise Error(e)
                found = True
    return Trial(found, Float64(perf_counter_ns() - start) / 1e9, calls)


def check_witnesses[W: Workload]() raises -> Int:
    """Run every task's property on its witness; returns the number of
    witnesses that don't behave as they should."""
    var bad = 0
    var ms = W.mutants()
    var ps = W.properties()
    var n = 0
    for task in W.tasks():
        if task.witness.byte_length() == 0:
            continue
        n += 1
        var args = W.parse(task.property, task.witness)
        var correct_args = args.copy()
        var with_bug = W.check(task.property, task.mutant, args)
        var without = W.check(task.property, 0, correct_args)
        var ok = with_bug and not with_bug.value()
        ok = ok and (not without or without.value())
        if not ok:
            bad += 1
            print(
                String(
                    W.name(),
                    " ",
                    ms[task.mutant],
                    " ",
                    ps[task.property],
                    " ",
                    task.witness,
                    ": with the bug ",
                    _outcome(with_bug),
                    ", without ",
                    _outcome(without),
                )
            )
    print(String(W.name(), ": ", n - bad, " of ", n, " witnesses behave"))
    return bad


def _outcome(r: Optional[Bool]) -> String:
    if not r:
        return "discarded"
    return "holds" if r.value() else "fails"


def run_workload[
    W: Workload
](strategies: List[Int], trials: Int, budget: Float64, first_seed: Int) raises:
    var ms = W.mutants()
    var ps = W.properties()
    var tasks = W.tasks()
    for strategy in strategies:
        # buckets: < 0.1 s, < 1 s, < 10 s, < budget, unsolved
        var buckets: List[Int] = [0, 0, 0, 0, 0]
        for task in tasks:
            var solved = 0
            var seconds = 0.0
            var tests = 0
            for t in range(trials):
                var r = run_trial[W](
                    task, strategy, UInt64(first_seed + t), budget
                )
                if r.found:
                    solved += 1
                seconds += r.seconds
                tests += r.tests
            var mean = seconds / Float64(trials)
            var b = 4
            if solved == trials:
                b = 0 if mean < 0.1 else (
                    1 if mean < 1 else (2 if mean < 10 else 3)
                )
            buckets[b] += 1
            print(
                String(
                    W.name(),
                    "\t",
                    strategy_names()[strategy],
                    "\t",
                    ms[task.mutant],
                    "\t",
                    ps[task.property],
                    "\t",
                    solved,
                    "/",
                    trials,
                    "\t",
                    _fixed(mean),
                    " s\t",
                    tests // trials,
                    " tests",
                )
            )
        print(
            String(
                "== ",
                W.name(),
                " ",
                strategy_names()[strategy],
                ": <0.1s ",
                buckets[0],
                ", <1s ",
                buckets[1],
                ", <10s ",
                buckets[2],
                ", <",
                budget,
                "s ",
                buckets[3],
                ", unsolved ",
                buckets[4],
                " (of ",
                len(tasks),
                " tasks)",
            )
        )


def _fixed(x: Float64) -> String:
    """`x` with 4 decimals."""
    var n = Int(x * 10000 + 0.5)
    var frac = String(n % 10000)
    while frac.byte_length() < 4:
        frac = "0" + frac
    return String(n // 10000, ".", frac)


def main() raises:
    var args = argv()
    var cmd = String(args[1]) if len(args) > 1 else "run"
    var workload = String(args[2]) if len(args) > 2 else "all"
    if cmd == "check":
        var bad = 0
        if workload == "all" or workload == "bst":
            bad += check_witnesses[Bst]()
        if workload == "all" or workload == "rbt":
            bad += check_witnesses[Rbt]()
        if workload == "all" or workload == "stlc":
            bad += check_witnesses[Stlc]()
        if bad > 0:
            raise Error(String(bad, " witnesses misbehave"))
        return
    if cmd != "run":
        raise Error("usage: etna check|run ...")
    var strategy = String(args[3]) if len(args) > 3 else "all"
    var trials = atol(args[4]) if len(args) > 4 else 10
    var budget = atof(args[5]) if len(args) > 5 else 10.0
    var first_seed = atol(args[6]) if len(args) > 6 else 1
    var strategies = List[Int]()
    var names = strategy_names()
    for i in range(len(names)):
        if strategy == "all" or strategy == names[i]:
            strategies.append(i)
    if len(strategies) == 0:
        raise Error(String("unknown strategy: ", strategy))
    if workload == "all" or workload == "bst":
        run_workload[Bst](strategies, trials, budget, first_seed)
    if workload == "all" or workload == "rbt":
        run_workload[Rbt](strategies, trials, budget, first_seed)
    if workload == "all" or workload == "stlc":
        run_workload[Stlc](strategies, trials, budget, first_seed)
