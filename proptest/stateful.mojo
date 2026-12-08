# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Stateful testing: random sequences of operations against a model.

Port of `hypothesis.stateful`. Hypothesis discovers `@rule`, `@invariant`,
`@precondition` and `@initialize` methods by reflection; in Mojo a state
machine instead numbers its rules and dispatches on the number:

```mojo
struct StackMachine(StateMachine):
    var model: List[Int]
    var stack: MyStack

    def __init__(out self):
        self.model = []
        self.stack = MyStack()

    def rule_count(self) -> Int:
        return 2

    def rule_name(self, rule: Int) -> String:
        return "push" if rule == 0 else "pop"

    def precondition(self, rule: Int) -> Bool:
        return rule == 0 or len(self.model) > 0   # pop needs an element

    def run_rule(mut self, rule: Int, mut data: ConjectureData) raises:
        if rule == 0:
            var x = data.draw(integers(), "x")
            self.model.append(x)
            self.stack.push(x)
        else:
            assert_equal(self.stack.pop(), self.model.pop())

    def check_invariants(self) raises:
        assert_equal(len(self.stack), len(self.model))

run_state_machine_as_test[StackMachine]()
```

A failure is reported as the (shrunk) sequence of steps:

```
state = StackMachine()
state.push(x=0)
state.pop()
```

Rule arguments are the labeled draws a rule makes. `Bundle[T]` holds
values produced by earlier steps for later steps to use (Hypothesis's
`Bundle`); `initialize_count`/`run_initialize` give rules that run exactly
once, first, in a random order (`@initialize`).
"""

from std.reflection import call_location, SourceLocation, reflect

from std.collections import Dict, Set
from std.memory import ArcPointer

from proptest.internal.data import (
    FILTER_LABEL,
    ConjectureData,
    is_unsatisfied_assumption,
)
from proptest.internal.choice import ChoiceValue, Constraints
from proptest.core import (
    run_test,
    _resolve_settings,
    _raise_failures,
    _check_deadline,
)
from std.time import perf_counter_ns
from proptest.settings import Settings, Verbosity, HealthCheck
from proptest.strategies.strategy import Drawable, format_value

comptime STATE_MACHINE_RUN_LABEL: UInt64 = 0x73746174656D61636869
comptime _NEVER_STOP_P = 1.52587890625e-05  # 2**-16


trait StateMachine(Deinitable, Movable):
    """A model of a system under test, driven by numbered rules."""

    def __init__(out self):
        """A fresh machine, in its initial state."""
        ...

    def rule_count(self) -> Int:
        """How many rules there are (numbered from 0)."""
        ...

    def rule_name(self, rule: Int) -> String:
        """The name printed for a rule in failure reports."""
        return String("rule", rule)

    def precondition(self, rule: Int) -> Bool:
        """Whether `rule` may run in the current state."""
        return True

    def run_rule(mut self, rule: Int, mut data: ConjectureData) raises:
        """Run one step: draw any arguments with `data.draw(strategy,
        "name")`, apply the operation, and check its result."""
        ...

    def check_invariants(self) raises:
        """Checked after initialization and after every step."""
        return

    def initialize_count(self) -> Int:
        """How many initialize rules there are; each runs exactly once,
        before any ordinary rule."""
        return 0

    def initialize_name(self, rule: Int) -> String:
        return String("initialize", rule)

    def run_initialize(mut self, rule: Int, mut data: ConjectureData) raises:
        return

    def teardown(mut self) raises:
        """Called at the end of every run, even a failing one."""
        return


trait TypedStateMachine(Deinitable, Movable):
    """A state machine whose steps are values of a `Transition` type
    (Rust proptest-state-machine's `ReferenceStateMachine` and
    `StateMachineTest` in one).

    Instead of numbered rules, each step draws a transition value from the
    current state and applies it. A `Variant` of one struct per operation
    works well, and so does a plain struct with a kind field:

    ```mojo
    @fieldwise_init
    struct Push(Copyable, Writable):
        var x: Int

    @fieldwise_init
    struct Pop(Copyable, Writable):
        pass

    struct StackMachine(TypedStateMachine):
        comptime Transition = Variant[Push, Pop]
        var model: List[Int]
        var stack: MyStack

        def __init__(out self):
            self.model = []
            self.stack = MyStack()

        def transition(self, mut data: ConjectureData) raises -> Self.Transition:
            if len(self.model) == 0 or data.draw(booleans()):
                return Push(data.draw(integers()))
            return Pop()

        def apply(mut self, t: Self.Transition) raises:
            if t.isa[Push]():
                self.model.append(t[Push].x)
                self.stack.push(t[Push].x)
            else:
                assert_equal(self.stack.pop(), self.model.pop())

    run_typed_state_machine_as_test[StackMachine]()
    ```

    A failure is reported as the transitions applied, each printed through
    `Writable`:

    ```
    state = StackMachine()
    state.apply(Push(x=0))
    state.apply(Pop())
    ```

    Draw only transitions that are valid in the current state. When the
    shrinker deletes a step, later steps are drawn again from the same
    choices in the new state, so they stay valid without the replay checks
    Rust's runner needs. `precondition` is for the rare transition that is
    easier to reject than to avoid. After three rejections in a row the
    program ends at that step (it isn't discarded).
    """

    comptime Transition: Drawable
    """The type of a step."""

    def __init__(out self):
        """A fresh machine, in its initial state."""
        ...

    def transition(self, mut data: ConjectureData) raises -> Self.Transition:
        """Draw the next step, given the current state."""
        ...

    def precondition(self, t: Self.Transition) -> Bool:
        """Whether `t` may be applied in the current state."""
        return True

    def apply(mut self, t: Self.Transition) raises:
        """Apply one step to the system and the model, and check its
        result."""
        ...

    def check_invariants(self) raises:
        """Checked at the start and after every step."""
        return

    def teardown(mut self) raises:
        """Called at the end of every run, even a failing one."""
        return


comptime BUNDLE_LABEL: UInt64 = 0x62756E646C65
comptime BUNDLE_ID_LABEL: UInt64 = 0x62756E646C655F6964


struct Bundle[T: Copyable & Drawable](Copyable, Sized):
    """A named collection of values produced by earlier steps, for later
    steps to use (Hypothesis's `Bundle`). Keep bundles as fields of the
    state machine.

    Each value gets an id when it is added, and a step that uses a value
    records its id, not its position (after libhegel). Both are choices
    recorded by value, so when the shrinker deletes an earlier step, later
    steps still add and use the same values; with positions, every later
    reference would shift.
    """

    var name: String
    var values: List[Self.T]
    var ids: List[Int]
    """The id of each value in `values`."""
    var used: Set[Int]
    """Every id given out in this test case, consumed values' included."""
    var max_id: Int
    """The largest id given out (-1 before the first)."""

    def __init__(out self, name: String):
        self.name = name
        self.values = List[Self.T]()
        self.ids = List[Int]()
        self.used = Set[Int]()
        self.max_id = -1

    def __len__(self) -> Int:
        return len(self.values)

    def add(mut self, mut data: ConjectureData, var value: Self.T) raises:
        """Add a value (Hypothesis's `target=bundle`), drawing its id.

        A new test case gives out the smallest unused id. A replayed id is
        kept unless it is already in use, when it becomes the smallest
        unused one. The choice ranges over `[0, max_id + 2]`, so an id
        stays in range when one earlier addition is deleted.
        """
        var fallback = 0
        while fallback in self.used:
            fallback += 1
        var hi = self.max_id + 2
        var w = List[Float64](length=hi + 1, fill=0.0)
        w[fallback] = 1.0
        data.start_span(BUNDLE_ID_LABEL)
        var c = Constraints.integer(
            Int128(0), Int128(hi), weights=ArcPointer(w^)
        )
        var raw = Int(data._choose(c, None).i)
        var id = fallback if raw in self.used else raw
        # record the id, not the choice: lowering a choice that repairs to
        # the same id then changes nothing, so the shrinker can't make ids
        # depend on position again
        data._record(ChoiceValue(integer=Int128(id)), c^, False)
        data.stop_span()
        self.used.add(id)
        self.max_id = max(self.max_id, id)
        self.ids.append(id)
        self.values.append(value^)

    def _draw_index(self, mut data: ConjectureData) raises -> Int:
        """The position of a value drawn by id: uniformly among the values
        in a new test case; a replayed id that is gone becomes the largest
        id below it (or the smallest id), so references shrink towards
        earlier values."""
        var n = len(self.values)
        if n == 0:
            data.mark_invalid(String("empty bundle ", self.name))
        var hi = self.max_id + 1
        var w = List[Float64](length=hi + 1, fill=0.0)
        for id in self.ids:
            w[id] = 1.0 / Float64(n)
        data.start_span(BUNDLE_LABEL)
        var c = Constraints.integer(
            Int128(0), Int128(hi), weights=ArcPointer(w^)
        )
        var raw = Int(data._choose(c, None).i)
        var best = -1
        var best_id = -1
        var lowest = 0
        for i in range(n):
            var id = self.ids[i]
            if id <= raw and id > best_id:
                best = i
                best_id = id
            if id < self.ids[lowest]:
                lowest = i
        if best < 0:
            best = lowest
        data._record(ChoiceValue(integer=Int128(self.ids[best])), c^, False)
        data.stop_span()
        return best

    def draw(self, mut data: ConjectureData) raises -> Self.T:
        """One of the values, shrinking towards the earliest added. The
        rule's precondition must ensure the bundle is non-empty."""
        var i = self._draw_index(data)
        var v = self.values[i].copy()
        if (
            data.is_final
            and data.collect_step_draws
            and data.depth == data.report_depth
        ):
            data.step_draws.append(
                String(self.name, "[", self.ids[i], "]=", format_value(v))
            )
        return v^

    def consume(mut self, mut data: ConjectureData) raises -> Self.T:
        """Like `draw`, but also removes the value (Hypothesis's
        `consumes(bundle)`). Its id isn't given out again."""
        var i = self._draw_index(data)
        var id = self.ids.pop(i)
        var v = self.values.pop(i)
        if (
            data.is_final
            and data.collect_step_draws
            and data.depth == data.report_depth
        ):
            data.step_draws.append(
                String("consumes(", self.name, "[", id, "])=", format_value(v))
            )
        return v^


comptime FEATURE_LABEL: UInt64 = 0x66656174757265


struct FeatureFlags(Movable):
    """Swarm testing (port of `hypothesis.strategies._internal.featureflags`).

    Each test case disables a random subset of the rules, which makes
    programs that hammer a few operations far more likely than uniform
    rule choice would. The flags "shrink open": the simplest choice enables
    a rule, so shrinking can use any rule.
    """

    var p_disabled: Float64
    var disabled: Dict[Int, Bool]
    var at_least_one_of: Set[Int]

    def __init__(out self, mut data: ConjectureData, n_rules: Int) raises:
        data.start_span(FEATURE_LABEL)
        self.p_disabled = (
            Float64(data.draw_integer(Int128(0), Int128(254))) / 255
        )
        data.stop_span()
        self.disabled = Dict[Int, Bool]()
        self.at_least_one_of = Set[Int]()
        for r in range(n_rules):
            self.at_least_one_of.add(r)

    def is_enabled(
        mut self, mut data: ConjectureData, rule: Int
    ) raises -> Bool:
        data.start_span(FEATURE_LABEL)
        var forced: Optional[Bool] = None
        if len(self.at_least_one_of) == 1 and rule in self.at_least_one_of:
            forced = False
        elif rule in self.disabled:
            forced = self.disabled[rule]
        var is_disabled = data.draw_boolean(self.p_disabled, forced=forced)
        self.disabled[rule] = is_disabled
        if rule in self.at_least_one_of and not is_disabled:
            self.at_least_one_of = Set[Int]()
        if rule in self.at_least_one_of:
            self.at_least_one_of.remove(rule)
        data.stop_span()
        return not is_disabled


def _rule_is_enabled[
    M: StateMachine
](
    machine: M,
    mut data: ConjectureData,
    mut flags: FeatureFlags,
    rule: Int,
) raises -> Bool:
    # the precondition first: checking a flag draws a choice
    return machine.precondition(rule) and flags.is_enabled(data, rule)


def _choose_rule[
    M: StateMachine
](
    machine: M,
    mut data: ConjectureData,
    mut flags: FeatureFlags,
    n_rules: Int,
) raises -> Int:
    """`sampled_from(rules).filter(valid and enabled)`, drawn as Hypothesis's
    `SampledFromStrategy.do_filtered_draw` draws it: three tries, then a
    choice among the rules that are left."""
    var bad = Set[Int]()
    for _ in range(3):
        data.start_span(FILTER_LABEL)
        var k = Int(data.draw_integer(Int128(0), Int128(n_rules - 1)))
        if k not in bad and _rule_is_enabled(machine, data, flags, k):
            data.stop_span()
            return k
        data.stop_span(discard=True)
        if len(bad) == 0:
            data.event("Retried draw of a rule to find an enabled one")
        bad.add(k)
    var n_good = n_rules - len(bad)
    if n_good == 0:
        data.mark_invalid("no rule was both valid and enabled")
    data.start_span(FILTER_LABEL)
    # guess a position among the rules left, before knowing how many are
    # left, and take that rule if there are enough
    var guess = Int(data.draw_integer(Int128(0), Int128(n_good - 1)))
    var allowed = List[Int]()
    var rule = -1
    for i in range(n_rules):
        if i not in bad and _rule_is_enabled(machine, data, flags, i):
            allowed.append(i)
            if len(allowed) > guess:
                rule = i
                break
    if rule < 0:
        if len(allowed) == 0:
            data.mark_invalid("no rule was both valid and enabled")
        rule = allowed[
            Int(data.draw_integer(Int128(0), Int128(len(allowed) - 1)))
        ]
    data.stop_span(discard=True)
    # then draw the rule as a first try that found it draws it (its flag is
    # decided now, so that draw is forced too): once the shrinker deletes
    # the discarded spans, the test case reads as if it had
    data.start_span(FILTER_LABEL)
    _ = data.draw_integer(Int128(0), Int128(n_rules - 1), forced=Int128(rule))
    _ = flags.is_enabled(data, rule)
    data.stop_span()
    return rule


comptime _ATTEMPT_MULTIPLIER = 10
"""Up to `_ATTEMPT_MULTIPLIER * max_steps` steps are tried, counting those
an `assume` rejects (libhegel's `ATTEMPT_MULTIPLIER`)."""
comptime _MIN_ATTEMPTS_WITHOUT_SUCCESS = 1000
"""Until a step succeeds, at least this many are tried (libhegel's
`MIN_ATTEMPTS_WITHOUT_SUCCESS`)."""


def _must_stop(
    data: ConjectureData, steps: Int, attempts: Int, max_steps: Int
) -> Optional[Bool]:
    """Whether the program must stop before step `attempts + 1`, having
    completed `steps` (None: draw it)."""
    var cap = max_steps * _ATTEMPT_MULTIPLIER
    if steps == 0:
        cap = max(cap, _MIN_ATTEMPTS_WITHOUT_SUCCESS)
    if steps >= max_steps or attempts >= cap:
        return True
    if steps < 1:
        return False
    if data.length > (data.max_length // 10) * 8:
        return True
    return None


def _reject_step(mut data: ConjectureData, step_depth: Int):
    """End the spans a step rejected by `assume` left open, and the step's
    own span (at `step_depth`), marked discarded so that the shrinker
    deletes it early."""
    while data.depth > step_depth:
        data.stop_span()
    data.stop_span(discard=True)
    data.collect_step_draws = False
    data.report_depth = 0


def _call_text(name: String, var args: List[String]) -> String:
    var s = String("state.", name, "(")
    for k in range(len(args)):
        if k > 0:
            s += ", "
        s += args[k]
    s += ")"
    return s^


def run_state_machine[
    M: StateMachine
](mut data: ConjectureData, max_steps: Int, deadline_ns: Int = -1) raises:
    """Run one random program against a fresh `M` (the body of
    Hypothesis's `run_state_machine`). With `deadline_ns >= 0`, each step
    (the rule and the invariant checks after it, excluding time spent
    drawing data) must finish within the deadline."""
    var machine = M()
    if data.is_final:
        data.note(String("state = ", reflect[M].base_name(), "()"))
    var failure: Optional[Error] = None
    try:
        machine.check_invariants()
        # initialize rules, each once, in a random order
        var pending = List[Int]()
        for i in range(machine.initialize_count()):
            pending.append(i)
        var steps = 0
        var attempts = 0
        var flags: Optional[FeatureFlags] = None
        while True:
            data.start_span(STATE_MACHINE_RUN_LABEL)
            var step_depth = data.depth
            var must_stop = _must_stop(data, steps, attempts, max_steps)
            if len(pending) > 0:
                must_stop = False
            if data.draw_boolean(_NEVER_STOP_P, forced=must_stop):
                data.stop_span()
                break
            attempts += 1
            data.report_depth = data.depth
            data.collect_step_draws = data.is_final
            data.step_draws = List[String]()
            var name: String
            var step_start = perf_counter_ns()
            var drawn_before = data.draw_time_ns
            if len(pending) > 0:
                var k = Int(
                    data.draw_integer(Int128(0), Int128(len(pending) - 1))
                )
                var rule = pending.pop(k)
                name = machine.initialize_name(rule)
                machine.run_initialize(rule, data)
            else:
                var n_rules = machine.rule_count()
                var any_valid = False
                for r in range(n_rules):
                    if machine.precondition(r):
                        any_valid = True
                        break
                if not any_valid:
                    raise Error(
                        "InvalidDefinition: no rule's precondition holds, so"
                        " the state machine cannot make progress"
                    )
                if not flags:
                    flags = FeatureFlags(data, n_rules)
                var rule = _choose_rule(machine, data, flags.value(), n_rules)
                name = machine.rule_name(rule)
                # don't charge rule selection to the step's deadline
                step_start = perf_counter_ns()
                drawn_before = data.draw_time_ns
                try:
                    machine.run_rule(rule, data)
                except e:
                    if is_unsatisfied_assumption(e) and not data.frozen:
                        # an `assume` in a rule rejects the step, not the
                        # test case (after libhegel)
                        _reject_step(data, step_depth)
                        continue
                    if data.is_final:
                        data.note(_call_text(name, data.step_draws.copy()))
                    data.collect_step_draws = False
                    data.report_depth = 0
                    raise e^
            steps += 1
            if data.is_final:
                data.note(_call_text(name, data.step_draws.copy()))
            data.collect_step_draws = False
            data.report_depth = 0
            machine.check_invariants()
            _check_deadline(
                data,
                step_start + (data.draw_time_ns - drawn_before),
                deadline_ns,
            )
            data.stop_span()
    except e:
        failure = e^
    if data.is_final:
        data.note("state.teardown()")
    machine.teardown()
    if failure:
        raise failure.take()


@always_inline
def run_state_machine_as_test[
    M: StateMachine
](
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Run random programs of up to `settings.stateful_step_count` steps
    against `M`, raising with the shrunk failing program if one fails."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    s.suppress_health_check.append(HealthCheck.data_too_large)
    s.suppress_health_check.append(HealthCheck.large_base_example)
    # Rule arguments aren't reported per argument, so explaining them would
    # only cost time.
    s.phases.explain = False
    var max_steps = s.stateful_step_count
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {max_steps, deadline}:
        run_state_machine[M](data, max_steps, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)


comptime TRANSITION_LABEL: UInt64 = 0x7472616E736974696F6E


def run_typed_state_machine[
    M: TypedStateMachine
](mut data: ConjectureData, max_steps: Int, deadline_ns: Int = -1) raises:
    """Run one random sequence of transitions against a fresh `M`. With
    `deadline_ns >= 0`, each step (applying the transition and checking the
    invariants, not drawing it) must finish within the deadline."""
    var machine = M()
    if data.is_final:
        data.note(String("state = ", reflect[M].base_name(), "()"))
    var failure: Optional[Error] = None
    try:
        machine.check_invariants()
        var steps = 0
        var attempts = 0
        while True:
            data.start_span(STATE_MACHINE_RUN_LABEL)
            var step_depth = data.depth
            var must_stop = _must_stop(data, steps, attempts, max_steps)
            if data.draw_boolean(_NEVER_STOP_P, forced=must_stop):
                data.stop_span()
                break
            attempts += 1
            # transition(...).filter(precondition), as Hypothesis's rules
            var chosen: Optional[M.Transition] = None
            var rejected = False
            for _ in range(3):
                data.start_span(FILTER_LABEL)
                data.start_span(TRANSITION_LABEL)
                var t: M.Transition
                try:
                    t = machine.transition(data)
                except e:
                    if is_unsatisfied_assumption(e) and not data.frozen:
                        rejected = True
                        break
                    raise e^
                data.stop_span()
                if machine.precondition(t):
                    data.stop_span()
                    chosen = t^
                    break
                data.stop_span(discard=True)
            if rejected:
                _reject_step(data, step_depth)
                continue
            if not chosen:
                # end the program here rather than discard the steps so far
                data.stop_span()
                break
            var t = chosen.take()
            var step_start = perf_counter_ns()
            var drawn_before = data.draw_time_ns
            try:
                machine.apply(t)
            except e:
                if is_unsatisfied_assumption(e) and not data.frozen:
                    _reject_step(data, step_depth)
                    continue
                if data.is_final:
                    data.note(String("state.apply(", format_value(t), ")"))
                raise e^
            steps += 1
            if data.is_final:
                data.note(String("state.apply(", format_value(t), ")"))
            machine.check_invariants()
            _check_deadline(
                data,
                step_start + (data.draw_time_ns - drawn_before),
                deadline_ns,
            )
            data.stop_span()
    except e:
        failure = e^
    if data.is_final:
        data.note("state.teardown()")
    machine.teardown()
    if failure:
        raise failure.take()


@always_inline
def run_typed_state_machine_as_test[
    M: TypedStateMachine
](
    settings: Settings = Settings(),
    *,
    location: Optional[SourceLocation] = None,
) raises:
    """Run random sequences of up to `settings.stateful_step_count`
    transitions against `M`, raising with the shrunk failing sequence if
    one fails."""
    var loc = location.value() if location else call_location()
    var s = _resolve_settings(settings, loc)
    s.suppress_health_check.append(HealthCheck.data_too_large)
    s.suppress_health_check.append(HealthCheck.large_base_example)
    s.phases.explain = False
    var max_steps = s.stateful_step_count
    var deadline = s.deadline_ns()

    def run_one(mut data: ConjectureData) raises {max_steps, deadline}:
        run_typed_state_machine[M](data, max_steps, deadline)

    var report = run_test(run_one, s, String(loc))
    _raise_failures(report, String(loc), s)
