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
    pixi run etna run [WORKLOAD|all] [STRATEGIES] [TRIALS] [BUDGET] [FIRST_SEED] [COST_MS]
    pixi run etna shrink [stlc] [bespoke|typed] [TRIALS] [BUDGET] [FIRST_SEED]

`check` runs each property on its witness: it must fail with the task's
mutant and hold (or be discarded) without one. The workloads are `bst`,
`rbt` and `stlc`.

A strategy is `GENERATOR[+thin[K][xT]][-RUNNER][:ENERGY[:UTILITY]]`. The
generators:

- `bespoke`: valid inputs by construction;
- `typed`: any value of the type, invalid ones rejected with `assume`.

`+thin` draws the inputs with `thinned` (K candidates, default 8, and
strength T, default 2).

The runners:

- none: `run_test`, 1000 test cases at a time;
- `fuzz`: the fuzz loop (`FuzzTarget.fuzz`), whose corpus mutates each
  entry it picks `ENERGY` times in a row (default 1);
- `quick`: a QuickCheck loop written with the kit (`Session.generate`
  until a failure);
- `heap`, `fifo`, `filo`, `static`, `monotonic`, `resetting`: the paper's
  seed pools (`HeapPool`, `QueuePool`, `SingletonPool`), run by a loop
  written with the kit, with `ENERGY` (default 100) and a `UTILITY`:
  `size` (the number of choices, the default) or `features` (how many
  distinct features the test case covered).

`STRATEGIES` is a comma-separated list, `all` (`bespoke`, `typed`,
`bespoke-fuzz`, `typed-fuzz`) or `kit` (`typed-quick` and the six pools
over `typed`). `COST_MS` makes each run of a property take that many
milliseconds longer, as if it were expensive (default 0). Defaults:
`run all all 10 10 1 0`. ETNA's budget is 60 seconds.

`shrink` compares shrinkers, as the paper's Section 6.4 does: each trial
finds a failure with a QuickCheck loop, then shrinks it with the
integrated shrinker alone, and with `with_shrinker` and the workload's
value-level shrinker (only `stlc` has one), and prints the sizes.
"""

from std.math import exp, log
from std.memory import ArcPointer
from std.sys import argv
from std.time import perf_counter_ns

from proptest import (
    ConjectureData,
    HeapPool,
    QueuePool,
    Strategy as StrategyTrait,
    thinned,
    with_shrinker,
    ChoiceValue,
    Choices,
    Random,
    SeedPool,
    Session,
    SingletonPool,
    TestCase,
    Settings,
    Phases,
    Verbosity,
    HealthCheck,
    assume,
    run_test,
    fuzz_target_data,
)
from proptest.internal.provider import Constants, Provider
from workload import Task, Workload, GEN_BESPOKE, GEN_TYPED, index_of
from bst import Bst
from rbt import Rbt
from stlc import Stlc

comptime FOUND = "etna: the property failed"
comptime ROUND = 1000
"""Test cases per run of the engine: the budget is checked between runs."""


comptime RUN = 0
comptime FUZZ = 1
comptime QUICK = 2
comptime HEAP = 3
comptime FIFO = 4
comptime FILO = 5
comptime STATIC = 6
comptime MONOTONIC = 7
comptime RESETTING = 8


def runner_names() -> List[String]:
    return [
        "",
        "fuzz",
        "quick",
        "heap",
        "fifo",
        "filo",
        "static",
        "monotonic",
        "resetting",
    ]


@fieldwise_init
struct Strategy(Copyable):
    var name: String
    var generator: Int
    var runner: Int
    var energy: Int
    var by_features: Bool
    """The pools' utility: features covered, or else the number of
    choices."""
    var thin: Int
    """Candidates per input for `thinned` (0: no thinning)."""
    var strength: Int
    """`thinned`'s strength."""


def parse_strategy(name: String) raises -> Strategy:
    var parts = name.split(":")
    var base = String(parts[0])
    var generator: Int
    var rest: String
    if base.startswith("bespoke"):
        generator = GEN_BESPOKE
        rest = String(base[byte=7:])
    elif base.startswith("typed"):
        generator = GEN_TYPED
        rest = String(base[byte=5:])
    else:
        raise Error(String("unknown generator: ", name))
    # `+thin[K][xT]`: the inputs drawn with `thinned`
    var thin = 0
    var strength = 2
    if rest.startswith("+thin"):
        var dash = rest.find("-")
        var end = dash.value() if dash else rest.byte_length()
        var spec = String(rest[byte=5:end])
        var runner_part = String(rest[byte=end:])
        rest = runner_part^
        thin = 8
        var x = spec.find("x")
        if x:
            strength = atol(spec[byte = x.value() + 1 :])
            var count = String(spec[byte = : x.value()])
            spec = count^
        if spec.byte_length() > 0:
            thin = atol(spec)
        if thin < 1 or strength < 1:
            raise Error(String("bad thinning: ", name))
    var runner = RUN
    if rest.byte_length() > 0:
        if not rest.startswith("-"):
            raise Error(String("unknown strategy: ", name))
        runner = index_of(runner_names(), String(rest[byte=1:]))
    var energy = 1 if runner == FUZZ else 100
    if len(parts) > 1:
        energy = atol(parts[1])
        if energy < 1:
            raise Error(String("energy must be positive: ", name))
    var by_features = False
    if len(parts) > 2:
        if parts[2] == "features":
            by_features = True
        elif parts[2] != "size":
            raise Error(String("unknown utility: ", name))
    if len(parts) > 3:
        raise Error(String("unknown strategy: ", name))
    return Strategy(
        name, generator, runner, energy, by_features, thin, strength
    )


def parse_strategies(arg: String) raises -> List[Strategy]:
    var names = List[String]()
    for part in arg.split(","):
        if part == "all":
            names.extend(["bespoke", "typed", "bespoke-fuzz", "typed-fuzz"])
        elif part == "kit":
            names.extend(
                [
                    "typed-quick",
                    "typed-heap",
                    "typed-fifo",
                    "typed-filo",
                    "typed-static",
                    "typed-monotonic",
                    "typed-resetting",
                ]
            )
        else:
            names.append(String(part))
    var out = List[Strategy]()
    for n in names:
        out.append(parse_strategy(n))
    return out^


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
](
    task: Task,
    strategy: Strategy,
    seed: UInt64,
    budget: Float64,
    cost_ns: Int,
) raises -> Trial:
    var generator = strategy.generator
    var runner = strategy.runner
    var thinning = strategy.thin > 0
    var inputs = thinned(
        Inputs[W](generator, task.property),
        candidates=max(strategy.thin, 1),
        strength=strategy.strength,
    )
    var p = task.property
    var m = task.mutant
    var start = perf_counter_ns()
    var deadline = start + Int(budget * 1e9)
    var calls = 0
    var found = False
    var restart = 0
    while not found and perf_counter_ns() < deadline:

        def test(
            mut data: ConjectureData,
        ) raises {p, m, generator, thinning, inputs, cost_ns, mut calls}:
            calls += 1
            var args: W.Args
            if thinning:
                args = data.draw(inputs).args.copy()
            else:
                args = W.draw(generator, p, data)
            if cost_ns > 0:
                # an expensive test: running it costs `cost_ns`, whatever
                # its outcome
                var end = perf_counter_ns() + cost_ns
                while perf_counter_ns() < end:
                    pass
            var r = W.check(p, m, args)
            if not r:
                assume(False)
            if not r.value():
                raise Error(FOUND)

        # The budget is checked between test cases (or runs of the
        # engine), never inside the test, whose outcome must depend only
        # on its choices. A run can also end without a failure (too many
        # invalid test cases, or nothing left to generate); either way
        # the next starts with the next seed.
        var s = settings(seed * 1_000_003 + UInt64(restart))
        restart += 1
        if runner == FUZZ:
            var target = fuzz_target_data(test, s)
            try:
                _ = target.fuzz(
                    seconds=Float64(deadline - perf_counter_ns()) / 1e9,
                    energy=strategy.energy,
                )
            except e:
                if FOUND not in String(e):
                    raise e^
                found = True
        elif runner == RUN:
            var report = run_test(test, s, "etna")
            for e in report.errors:
                if FOUND not in e:
                    raise Error(e)
                found = True
        else:
            found = run_kit(test, s, strategy, deadline)
    return Trial(found, Float64(perf_counter_ns() - start) / 1e9, calls)


# ===----------------------------------------------------------------------=== #
# Thinning
# ===----------------------------------------------------------------------=== #


struct Drawn[T: Copyable & Deinitable](Copyable, Writable):
    """A property's inputs, as a strategy's value."""

    var args: Self.T

    def __init__(out self, var args: Self.T):
        self.args = args^

    def write_to(self, mut writer: Some[Writer]):
        writer.write("<inputs>")


@fieldwise_init
struct Inputs[W: Workload](Copyable, StrategyTrait):
    """A property's inputs, from a workload's generator, as a strategy (for
    `thinned`)."""

    comptime Value = Drawn[Self.W.Args]
    var generator: Int
    var property: Int

    def do_draw(self, mut data: ConjectureData) raises -> Self.Value:
        return Drawn(Self.W.draw(self.generator, self.property, data))


# ===----------------------------------------------------------------------=== #
# Runners written with the kit
# ===----------------------------------------------------------------------=== #


struct Fresh(SeedPool):
    """A pool that keeps nothing: every test case is generated afresh
    (QuickCheck's loop)."""

    def __init__(out self):
        pass

    def __len__(self) -> Int:
        return 0

    def sample(mut self, mut random: Random) -> Optional[TestCase]:
        return None

    def offer(mut self, tc: TestCase, parent: Optional[TestCase]) -> Bool:
        return False

    def best(self) -> Optional[TestCase]:
        return None


def pool_loop[
    F: def(mut ConjectureData) raises, P: SeedPool
](mut s: Session[F], var pool: P, deadline: Int) raises -> Bool:
    """The paper's feedback-guided runner (its Fig. 14): mutate what the
    pool samples, or generate afresh, until a failure (True), the
    deadline or exhaustion."""
    while perf_counter_ns() < deadline and not s.exhausted():
        var parent = pool.sample(s.random)
        var tc = s.run(s.mutate(parent.value())) if parent else s.generate()
        if tc.failed():
            if FOUND not in tc.error():
                raise Error(tc.error())
            return True
        _ = pool.offer(tc, parent)
    return False


def run_kit[
    F: def(mut ConjectureData) raises
](
    var test: F, settings: Settings, strategy: Strategy, deadline: Int
) raises -> Bool:
    var s = Session(test^, settings)
    var by_features = strategy.by_features
    var energy = strategy.energy

    def utility(tc: TestCase) {var by_features} -> Float64:
        if by_features:
            return Float64(len(tc.features()))
        return Float64(tc.size())

    var r = strategy.runner
    if r == QUICK:
        return pool_loop(s, Fresh(), deadline)
    if r == HEAP:
        return pool_loop(s, HeapPool(utility, energy=energy), deadline)
    if r == FIFO:
        return pool_loop(s, QueuePool(utility, energy=energy), deadline)
    if r == FILO:
        return pool_loop(
            s, QueuePool(utility, energy=energy, lifo=True), deadline
        )
    if r == STATIC:
        return pool_loop(s, SingletonPool(utility), deadline)
    if r == MONOTONIC:
        return pool_loop(s, SingletonPool(utility, energy=energy), deadline)
    return pool_loop(
        s, SingletonPool(utility, energy=energy, resetting=True), deadline
    )


# ===----------------------------------------------------------------------=== #
# Shrinking: the integrated shrinker, then with a value-level shrinker
# ===----------------------------------------------------------------------=== #


def _replay(choices: Choices) -> ConjectureData:
    return ConjectureData(
        choices.copy(), Provider(Random(0), ArcPointer(Constants()))
    )


struct Shrunk(Copyable):
    var found: Bool
    var original: Int
    var integrated: Int
    var with_values: Int
    var integrated_calls: Int
    var value_calls: Int

    def __init__(out self):
        self.found = False
        self.original = 0
        self.integrated = 0
        self.with_values = 0
        self.integrated_calls = 0
        self.value_calls = 0


def shrink_trial[
    W: Workload
](task: Task, generator: Int, seed: UInt64, budget: Float64) raises -> Shrunk:
    """Find a failure with `generator`, then shrink it with the integrated
    shrinker alone, and with `with_shrinker` and the workload's shrinker
    (the same failure: its choices and a last one, for no shrink
    steps)."""
    var out = Shrunk()
    var p = task.property
    var m = task.mutant
    var plain = Inputs[W](generator, p)

    def smaller(d: Drawn[W.Args]) raises -> List[Drawn[W.Args]]:
        var out = List[Drawn[W.Args]]()
        for a in W.shrink(d.args):
            out.append(Drawn(a.copy()))
        return out^

    var shrinkable = with_shrinker(plain.copy(), smaller)

    def test_plain(mut data: ConjectureData) raises {p, m, plain}:
        var args = data.draw(plain).args.copy()
        var r = W.check(p, m, args)
        if not r:
            assume(False)
        if not r.value():
            raise Error(FOUND)

    def test_values(mut data: ConjectureData) raises {p, m, shrinkable}:
        var args = data.draw(shrinkable).args.copy()
        var r = W.check(p, m, args)
        if not r:
            assume(False)
        if not r.value():
            raise Error(FOUND)

    def size_plain(c: Choices) raises {plain} -> Int:
        var data = _replay(c)
        return W.size(data.draw(plain).args)

    def size_values(c: Choices) raises {shrinkable} -> Int:
        var data = _replay(c)
        return W.size(data.draw(shrinkable).args)

    var s = Settings(seed=seed, database=None, deadline=None)
    var a = Session(test_plain, s)
    var deadline = perf_counter_ns() + Int(budget * 1e9)
    var failure = Optional[TestCase]()
    while perf_counter_ns() < deadline and not a.exhausted():
        var tc = a.generate()
        if tc.failed():
            failure = tc
            break
    if not failure:
        return out^
    out.found = True
    var tc = failure.value()
    out.original = size_plain(tc.choices())
    var calls = a.calls()
    var shrunk = a.shrink(tc)
    out.integrated = size_plain(shrunk.choices())
    out.integrated_calls = a.calls() - calls
    var b = Session(test_values, s)
    var choices = tc.choices()
    choices.append(ChoiceValue(boolean=False))
    var again = b.run(choices)
    if not again.failed():
        raise Error("etna shrink: the failure did not replay")
    calls = b.calls()
    var shrunk_b = b.shrink(again)
    out.with_values = size_values(shrunk_b.choices())
    out.value_calls = b.calls() - calls
    return out^


def shrink_workload[
    W: Workload
](generator: Int, trials: Int, budget: Float64, first_seed: Int) raises:
    var ms = W.mutants()
    var ps = W.properties()
    var log_integrated = 0.0
    var log_values = 0.0
    var n = 0
    var smaller = 0
    var larger = 0
    var total_original = 0
    var total_integrated = 0
    var total_values = 0
    var calls_integrated = 0
    var calls_values = 0
    for task in W.tasks():
        var found = 0
        var original = 0
        var integrated = 0
        var with_values = 0
        for t in range(trials):
            var r = shrink_trial[W](
                task, generator, UInt64(first_seed + t), budget
            )
            if not r.found:
                continue
            found += 1
            original += r.original
            integrated += r.integrated
            with_values += r.with_values
            calls_integrated += r.integrated_calls
            calls_values += r.value_calls
            log_integrated += log(Float64(r.original) / Float64(r.integrated))
            log_values += log(Float64(r.original) / Float64(r.with_values))
            n += 1
            if r.with_values < r.integrated:
                smaller += 1
            elif r.with_values > r.integrated:
                larger += 1
        total_original += original
        total_integrated += integrated
        total_values += with_values
        var d = Float64(max(found, 1))
        print(
            String(
                W.name(),
                "\t",
                ms[task.mutant],
                "\t",
                ps[task.property],
                "\t",
                found,
                "/",
                trials,
                "\tsizes: found ",
                _fixed(Float64(original) / d),
                ", integrated ",
                _fixed(Float64(integrated) / d),
                ", with values ",
                _fixed(Float64(with_values) / d),
            )
        )
    var k = Float64(max(n, 1))
    print(
        String(
            "== ",
            W.name(),
            " shrinking (",
            n,
            " failures): mean size found ",
            _fixed(Float64(total_original) / k),
            ", integrated ",
            _fixed(Float64(total_integrated) / k),
            " (",
            _fixed(exp(log_integrated / k)),
            "x smaller, ",
            calls_integrated // max(n, 1),
            " calls), with values ",
            _fixed(Float64(total_values) / k),
            " (",
            _fixed(exp(log_values / k)),
            "x smaller, ",
            calls_values // max(n, 1),
            " calls); with values smaller in ",
            smaller,
            ", larger in ",
            larger,
        )
    )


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
](
    strategies: List[Strategy],
    trials: Int,
    budget: Float64,
    first_seed: Int,
    cost_ns: Int,
) raises:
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
                    task, strategy, UInt64(first_seed + t), budget, cost_ns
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
                    strategy.name,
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
                strategy.name,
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
    var digits = String(n % 10000)
    var frac = String()
    for _ in range(4 - digits.byte_length()):
        frac += "0"
    frac += digits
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
    if cmd == "shrink":
        var gen = String(args[3]) if len(args) > 3 else "bespoke"
        var generator = GEN_TYPED if gen == "typed" else GEN_BESPOKE
        var trials = atol(args[4]) if len(args) > 4 else 10
        var budget = atof(args[5]) if len(args) > 5 else 10.0
        var first_seed = atol(args[6]) if len(args) > 6 else 1
        if workload == "all" or workload == "stlc":
            shrink_workload[Stlc](generator, trials, budget, first_seed)
        return
    if cmd != "run":
        raise Error("usage: etna check|run|shrink ...")
    var strategies = parse_strategies(
        String(args[3]) if len(args) > 3 else "all"
    )
    var trials = atol(args[4]) if len(args) > 4 else 10
    var budget = atof(args[5]) if len(args) > 5 else 10.0
    var first_seed = atol(args[6]) if len(args) > 6 else 1
    var cost_ns = Int(atof(args[7]) * 1e6) if len(args) > 7 else 0
    if workload == "all" or workload == "bst":
        run_workload[Bst](strategies, trials, budget, first_seed, cost_ns)
    if workload == "all" or workload == "rbt":
        run_workload[Rbt](strategies, trials, budget, first_seed, cost_ns)
    if workload == "all" or workload == "stlc":
        run_workload[Stlc](strategies, trials, budget, first_seed, cost_ns)
