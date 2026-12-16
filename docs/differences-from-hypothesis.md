# Differences from Hypothesis

proptest follows the design of Hypothesis's current engine closely: the
same choice types and constraints, the same simplicity order, the same
generation distributions and shrink passes. This document lists where it
differs and what it leaves out, and for each one says **why**: a Mojo
language limit, a missing library, a judgment about cost and benefit, or
simply time. It ends with a list of what would be practical to port next,
and of what has been ported since the first version of this document.

The facts about Mojo here were checked against Mojo 1.3.0.dev2026110505
(the version `pixi.toml` currently resolves to). Several of them are
limitations of a young language that may well be lifted; where so, the
section says what the port would look like afterwards.

Contents:

1. [Differences in the API](#1-differences-in-the-api)
2. [Differences in the engine](#2-differences-in-the-engine)
3. [Features not ported, or ported with changes](#3-features-not-ported-or-ported-with-changes)
4. [What is practical to port](#4-what-is-practical-to-port)

---

## 1. Differences in the API

### 1.1 Combinators are free functions: `map(s, f)`, not `s.map(f)`

**What.** `map`, `filter` and `flatmap` are free functions taking the
strategy as their first argument.

**Why.** The natural place for them is a default method on the `Strategy`
trait:

```mojo
trait Strategy(Deinitable, Movable):
    comptime Value: Copyable & Writable & Deinitable
    def do_draw(self, mut data: ConjectureData) raises -> Self.Value: ...

    def map[R: Copyable & Writable & Deinitable,
            F: (def(Self.Value) -> R) & Copyable](self, f: F) -> Mapped[Self, R, F]:
        return Mapped[Self, R, F](self.copy(), f)
```

The trait itself compiles, but no struct can then conform to it. For
`struct Ints(Strategy)` with `comptime Value = Int` the compiler reports:

```
error: 'Ints' does not implement all requirements for 'Strategy'
note: no 'map' candidates have type
  'def[R: ..., F: def(Int) -> R & Copyable](self: Ints, f: F) thin -> Mapped[Ints, R, F]'
note: candidate declared here with type
  'def[R: ..., F: def(_Self.Value) -> R & Copyable](self: Ints, f: F) thin -> Mapped[Ints, R, F]'
```

When the compiler checks that the struct satisfies the trait, it
substitutes `Int` for `Self.Value` in the expected signature but not in the
synthesized default method (which still says `_Self.Value`), and the two
closure types no longer match. Spelling the parameter as `Some[...]`
instead of a named type parameter fails the same way. It is a compiler bug
in how associated types are substituted inside closure types in default
trait methods; ordinary default methods (`label()`, for example) work.

**What a fix would allow.** Once that is fixed, `map`, `filter` and
`flatmap` can move onto the trait unchanged, keeping the free functions as
aliases. Nothing else in the design depends on this.

A related constraint shapes the combinator structs: a closure is only
`Copyable` if it captures with `{var^}`, and a `Copyable` bound on a
closure type parameter is not checked until instantiation (a lambda passes
`F: ... & Copyable` and then fails deep inside the generic code). So the
combinators take `var f: F` and are `Copyable` only `where conforms_to(F,
Copyable)`, rather than requiring copyable functions.

### 1.2 State machine rules are numbered

**What.** A `StateMachine` declares `rule_count()`, `rule_name(i)`,
`precondition(i)` and `run_rule(i, data)` and dispatches on the rule
number, where Hypothesis collects methods decorated with `@rule`,
`@precondition`, `@invariant` and `@initialize`.

**Why.** Two missing language features:

- **No user-defined decorators.** Mojo's decorators (`@fieldwise_init`,
  `@always_inline`, ...) are built into the compiler; a library cannot
  define `@rule`.
- **No method reflection.** `std.reflection.reflect[T]` can list a struct's
  *fields* (`field_names()`, `field_types()`, `field_ref`), but not its
  methods, so there is no way to find "every method marked as a rule" even
  by naming convention.

Rule *arguments* are drawn inside the rule body with `data.draw(s, "name")`
rather than declared as `@rule(x=integers())` for the same reason; this is
equivalent to Hypothesis's `st.data()` inside a rule, and the labels are
what appear in the printed steps.

**Choosing a rule.** As in Hypothesis's filtered `sampled_from`, a step
draws a rule up to three times, looking for one whose precondition
holds and that swarm testing hasn't disabled. After that it chooses
among the rules that are left, and the test case is invalid only if
none of them qualifies. Hypothesis leaves the fallback's draws in the
test case. proptest discards them (along with the three tries) and then
draws the chosen rule again, forced, as a first try that found it would
have. So once the shrinker deletes the discarded spans, the step reads
as if the first try had found the rule, and nothing is misaligned.

**Bundles hold values by id** (after libhegel's `draw_fresh_id` and
`draw_from_set`, `core/state.rs`). Hypothesis records a reference to a
bundle value as its position, shrinking towards the most recent. When
the shrinker deletes an earlier step that added a value, every later
position shifts, the steps use other values, and the shrink usually
fails. Here `Bundle.add(data, value)` draws an id: in a new test case
the smallest unused one, and on replay the recorded id, unless it is
already in use, when it becomes the smallest unused one. The choice
ranges over `[0, max + 2]` (`max`: the largest id given out so far), so
that ids stay in range after one deletion. `draw` and `consume` record
the id they pick over `[0, max + 1]`, uniform among the values in a new
test case. A replayed id that is gone becomes the largest id below it,
or the smallest id. So references shrink towards the earliest value,
not the latest: positions counted from the end, which Hypothesis's
order needs, would not survive deletions. Ids are per bundle (libhegel's
are per test case, shared by every pool). As in libhegel, the repaired
id is recorded, not the choice that led to it. Otherwise the shrinker
lowers every recorded id to 0 (each still repairs to the same id, so the
test case looks simpler), after which ids depend on position again. `add` takes `data`, which Hypothesis's `target=` doesn't need.

**An `assume` in a rule rejects the step** (after libhegel's
`rule_rejected`, `core/state_machine.rs`). In Hypothesis an `assume`
that fails inside a rule rejects the whole test case. Here the step's
span is marked discarded, so the shrinker deletes it early, the step
doesn't count towards `stateful_step_count`, and the program goes on.
Up to 10 x `stateful_step_count` steps are tried, and at least 1,000
until one succeeds, so a machine whose rules mostly reject still ends.
Whatever the rule did before the `assume` stays done (a consumed bundle
value stays consumed), as in libhegel, so call `assume` before changing
the machine. An `assume` in an initialize rule or an invariant still
rejects the test case. `TypedStateMachine` treats an `assume` in
`transition` or `apply` the same way.

**What a fix would allow.** With method reflection (even just "all methods
whose name starts with `rule_`"), `run_state_machine_as_test` could
generate the dispatch itself. Decorators would allow the Hypothesis API
almost verbatim.

**The typed alternative.** `TypedStateMachine` (from Rust's
proptest-state-machine) sidesteps the problem: a step is a value of an
associated `Transition` type (typically a `Variant` of one struct per
operation), drawn by `transition(data)` from the current state and
applied by `apply(t)`. Rules have no numbers or names; the report prints
each transition through `Writable` (`state.apply(Push(x=0))`). It differs
from Hypothesis's rules in three ways: there are no bundles or
initialize rules (keep values in the machine, and set up in `__init__`);
there is no swarm testing, since transitions have no rule index to
disable; and when `precondition` rejects three transitions in a row the
program ends at that step instead of the test case being discarded,
because only `transition` knows how to draw a valid one.

**Model-based commands.** `Command` (`commands.mojo`) is not in
Hypothesis. It follows RapidCheck's `rc::state` and Erlang QuickCheck:
each operation is a struct with its own `generate`, `precondition`,
`next_state` (on the model) and `run` (on the system under test, given
the model's prior state). `commands[C1, ..., Cn](model)` is a strategy for
whole programs generated from the model alone, run inside an ordinary
property. Programs are encoded like `lists()`, with a rejected
precondition handled as a rejected element, so they shrink like lists.
RapidCheck re-checks preconditions during shrinking. Here the later
commands are regenerated from the same choices in the new model state
instead, so a shrunk program is always valid.

### 1.3 `note`, `event`, `target` and `assume` with data are methods on `ConjectureData`

**What.** Hypothesis's `note(...)`, `event(...)` and `target(...)` are free
functions that find the current test case through a context variable. In
proptest they are methods of the `ConjectureData` passed to `given_data`
tests, composite strategies and stateful rules. (`assume` needs no context:
it raises a marker error, so it *is* a free function.)

**Why.** Mojo has no global variables ("global variables are not
supported; move this into a function body or use 'comptime'"), and
therefore no thread-locals or context variables. The stdlib does have an
internal mechanism (`_get_global` in `std.ffi`), but it is private and
undocumented, and building on it would tie proptest to stdlib internals.

### 1.4 `given` takes one to six strategies

**What.** There are six overloads of `given`, for one to six strategies,
and five `tuples` overloads (two to six). Hypothesis takes any number of
positional or keyword strategies, matched to the test's parameter names.

**Why.** Keyword matching needs `inspect.signature`, which has no Mojo
equivalent: a closure type does not expose its parameter names. Positional
arity is a matter of effort: Mojo has variadic parameter packs (`*Ts`), and
a single variadic `given`/`tuples` may be expressible with them, but the
interaction of packs with closure types and associated `Value` types was
not explored. The overloads are generated mechanically, so going beyond
six is easy; six covers nearly all real properties, and a `composite` or
`given_data` test handles the rest.

### 1.5 `composite(f)`, not `@composite`

Same reason as 1.2: no user decorators. `composite` takes a function
`def(mut ConjectureData) raises -> T`, which is exactly the body of a
Hypothesis composite strategy.

### 1.6 Strategy values must be `Movable` and `Writable`

**What.** `Strategy.Value` must conform to `Movable & Writable &
Deinitable` (the `Drawable` composition). A few strategies also need
`Copyable` values: `just`, `sampled_from`, `permutations` and `shared`
hand out copies of values they hold, `Bundle` keeps values for later
steps, and set elements and dictionary keys must be copyable.

**Why.** `Writable` because failures are reported by printing the drawn
values; Hypothesis can `repr` any Python object, Mojo can only format types
that opt in. Mojo's own `repr()` is too verbose to use for reports
(`repr(5)` is `Int(5)`, `repr([1])` is `List[Int]([Int(1)])`), so
proptest uses `write_to` formatting and quotes top-level strings itself.

Values don't need to be `Copyable` (from Rust proptest, which only asks
for `Debug`): the engine never keeps a value, because it rebuilds every
value from its choice sequence when it replays a test case. So tests can
generate unique handles and other move-only types, and `lazy_just(f)`
stands in for `just` with them. Two limits:
- In Mojo 1.3, `List.write_to` copies its elements, so a `List` of a
  move-only type can be drawn but not printed. It can't be a test
  argument, though a strategy can still use one internally.
- Values that can't be destroyed (linear types) are out of reach, because
  the engine must destroy the inputs of abandoned test cases.

### 1.7 Recursive data: no self-referential structs, and leaf bounds

**What.** `recursive()` works, but its example and test build nested-list
*strings* rather than a tree struct.

**Why.** Mojo cannot yet compile a struct that contains a collection of
itself. Both

```mojo
struct Tree(Copyable, Deinitable):
    var kids: List[Tree]
```

and the same with `List[ArcPointer[Tree]]` fail with
`field 'kids' has non-'Deinitable' type 'List[...Tree...]'`: the
conditional `Deinitable` conformance of `List` is evaluated before `Tree`'s
own conformance is known. Hypothesis's canonical recursive examples (JSON,
trees) need such types. `recursive()` itself is fine and will work with
recursive structs as soon as they compile.

**Leaf bounds.** As in Hypothesis, a draw that runs past `max_leaves` is
retried, and one with fewer than `min_leaves` is retried up to four times
before the test case is invalid. Three differences:

- proptest marks each abandoned attempt's span discarded, so the
  shrinker deletes all of them in one step; Hypothesis only closes it.
- Leaves are counted against the innermost `recursive()` being drawn,
  where Hypothesis counts each strategy's own. The two differ only when
  one `recursive()`'s base is drawn inside another's `extend`.
- Hypothesis rejects an `extend` that ignores its argument, which it
  finds by inspecting the function. Mojo can't inspect a function that
  way.

### 1.8 Telling distinct bugs apart (interesting origins)

**What.** Hypothesis identifies "the same bug" by the exception's type and
the file and line it was raised from, and shrinks each distinct bug
separately. proptest uses the `At <file>:<line>:<col>: <Kind>` prefix that
the `std.testing` assertions and `proptest.fail()` put on error messages.
Errors without such a prefix (`raise Error("...")`) are all treated as one
bug.

**Why.** A Mojo `Error` is a message plus an optional stack trace, and the
stack trace is only collected when the program runs with
`MODULAR_DEBUG=stack-trace-on-error`. There is no exception type
hierarchy for untyped `raises`, and no raise location. Using the whole
message would be wrong: messages usually contain the failing values
(`"x was 101"`), so every shrink step would look like a new bug and
shrinking would stall.

**Named failures (from Ephyra, not Hypothesis).** A test can name its
failure: `data.signature(name)` names any failure after it in the test
case, and `fail(msg, signature=name)` and `with_signature(name, e)` name
one error. The message then starts `Signature "name": `, and the origin
is `Signature "name"`, wherever the error was raised. Names split one
assertion into several bugs by what the input is like, and join checks
in several places into one; they also give plain `raise Error(...)`
errors distinct origins. An error's own name beats `data.signature`.
Crashes and timeouts in fork mode keep their origins (the parent, which
names them, doesn't see the child's signature). Hypothesis has no way to
name a failure; Ephyra's `signature()` overrides its default signature
the same way (added 2026-12-15).

**What could change.** Mojo's typed errors (`raises MyError`) carry a
static type, but a test function's signature is `raises` (untyped), so the
type is erased by the time the engine sees it. If `Error` recorded its
raise location (cheaply, as `call_location()` can), proptest could use it
directly and drop the message-prefix convention.

### 1.9 128-bit integers instead of arbitrary precision

**What.** Integer choices are `Int128`; `integers()` produces `Int`,
`integers_of[dtype]()` any fixed-width integer type.

**Why.** Mojo has no arbitrary-precision integer type in its standard
library. 128 bits holds every value of every Mojo integer type (including
`UInt64`), and choice *indices*, which are distances from `shrink_towards`,
fit in `UInt128`. Where Hypothesis relies on big integers, proptest works
around them:

- **Generation of unbounded integers.** Hypothesis draws in
  `[-2**128, 2**128]`; proptest uses `[-2**126, 2**126]` to stay inside
  `Int128`.
- **Collection indices.** Hypothesis's `choice_to_index` for strings and
  bytes is `alphabet**length`-sized and routinely exceeds any fixed width.
  proptest never materializes it: `choice_compare` compares collections
  structurally (shortlex by element order), which is the same order.
  `choice_from_index` for collections is computed in 128 bits and raises
  `ChoiceTooLarge` past that, which only matters for the "simplest"
  templates and exhaustive enumeration of small spaces, where indices are
  small.
- **`DataTree` child counts.** Capped at 2**120 ("too many to exhaust").

**Would a bigint help?** In two places, a little:

- An `integers()` over a bigint type, for testing code that uses one. That
  needs only a new strategy and wider integer choices, and is the main
  reason to want one.
- Exact collection indices, which would simplify `choice_from_index` and
  the `DataTree`'s counting. The structural comparison is faster than
  bigint arithmetic, so it would stay for ordering.

Everywhere else (floats, booleans, generation, shrinking) fixed width is
simpler and faster. A plausible design if Mojo gains a standard bigint:
keep `Int128` as the fast path for integer choices and add a separate
choice kind for big integers, used only by a big-integer strategy.

As for a "widely used bigint library": the closest is `decimo` (formerly
DeciMojo), which provides `BigInt`, `BigDecimal` and `Decimal128` and is
used by `linamo` in `~/src/mojo/repos/numerics`. It currently pins Mojo
`<1.3`, so it cannot be a dependency yet. A `decimo` strategy would be a
natural optional extension (see section 4), not a reason to change the
core.

---

## 2. Differences in the engine

### 2.1 Shrink-pass scheduling (ported, without `ChoiceTree`)

**What.** As in Hypothesis, the shrinker runs each pass a step at a time:
a step tries the pass at one *position* (a node, a span, a group of equal
choices...), resuming where the pass last stopped; after 10 straight
failures it jumps to random positions; after 20 it moves on to the next
pass; a pass is exhausted once every position has been tried on the
current shrink target; and after each round the passes that deleted
choices move to the front and the useless ones to the back
(`fixate_shrink_passes`). Per-pass statistics are printed at debug
verbosity, like Hypothesis's shrink-pass profiling.

**What differs, and why.** Hypothesis's passes are generator-like
functions of a `chooser`: a pass calls `chooser.choose(sequence,
condition)` several times per step (for instance a label, then a span with
that label, then a descendant span), and a `ChoiceTree` records which
*combinations* have been tried. Mojo has no generators or coroutines to
suspend a pass mid-step, so proptest's passes choose only their first
position from the scheduler and loop over the rest of the combination
inside the step. The scheduling behavior is the same at the level that
matters (cheap failing steps, random jumps when stalled, pass reordering);
what's lost is finer-grained resumption inside a step.

One visible consequence, shared with Hypothesis: which local minimum the
shrinker reaches depends on the order of attempts. The Die Hard state
machine has two minimal solutions (6 steps starting with `fill_big`, 8
starting with `fill_small`) that no single deletion or lowering connects;
with this scheduling, roughly one run in eight reports the 8-step one
(12 of seeds 0-99). libhegel's random `mutate_and_shrink` (2.8) doesn't
connect them either.

### 2.2 One shrink pass is missing

- **`normalize_unicode_chars` is ported.** It replaces characters with
  simpler related ones: case forms (from Mojo's `String.upper()` and
  `lower()`), and the characters of their NFD and NFKD decompositions and
  casefold (so `'À'` becomes `'A'`, `'ﬁ'` becomes `'F'`, a mathematical
  bold `'𝐓'` becomes `'T'`). Mojo's standard library has case mapping but
  no normalization or casefold data, so `tools/gen_unicode.mojo` generates a
  table of the decompositions (6,954 codepoints, from the Unicode
  Character Database), except for the 11,172 Hangul syllables, whose
  decomposition is computed with the Unicode standard's algorithm to keep
  the table small. The shrinker only parses the table when it meets a
  non-ASCII character. All four of Hypothesis's shrink-quality tests for
  this pass (issue 4725 among them) are ported and pass.
- **`widen_to_span_with_recorded_value`** replaces a strategy's choices with
  a *value hole* holding the value it produced, and asks the strategy at
  that position to re-encode the value (`_invert`) more simply, for
  example moving a value from a later `one_of` branch to an earlier one.
  **Why not:** it needs every strategy to implement inversion
  (value → choices), and the hole to hold a value of any type in the
  untyped choice sequence. The second is doable with type erasure (as
  `BoxedStrategy` does), but the first is a new obligation on every
  strategy. `reduce_each_alternative`, which is ported, covers the most
  common case.

### 2.3 Misaligned integer choices are clamped

**What.** When a replayed choice does not fit the constraints the test now
draws under (it is *misaligned*), Hypothesis substitutes the simplest
choice. proptest does the same, except that an integer that is merely out
of range is clamped into the range.

**Why.** This is a deliberate improvement rather than a limitation.
Misalignment is usually caused by the shrinker deleting part of a
collection, after which an index into it (`integers(0, len(xs) - 1)`) may
be out of range. Resetting it to 0 moves the index to the start of the
collection; clamping keeps it pointing at the end. In stateful tests that
check the most recent element, the reset turns a successful deletion into
a passing test, and the shrinker gets stuck with extra steps; with clamping
the buggy-set test in `tests/test_stateful.mojo` shrinks to the true
minimum every time (15 of 15 runs, against roughly 1 in 4 failures to do so
before). Termination is unaffected: the shrinker only accepts candidates
that are simpler by the sort order.

### 2.4 The `DataTree` is uncompressed and bounded, and so is the result cache

**What.** proptest's `DataTree` records every test case's choices in a
trie, generates novel prefixes, simulates attempts to avoid re-running
known ones, detects exhaustion, and detects *flaky strategies* (data
generation that makes different choices, or a different number of them,
after the same earlier choices), reported as `FlakyStrategyDefinition`.
Unlike Hypothesis's it does not compress runs of single-child nodes into
one node; instead a node keeps its first child inline and has a `Dict`
only for the others. The tree stops growing at `MAX_TREE_NODES` (500,000)
nodes: after that, the part of a test case past the existing nodes isn't
recorded, as if the test case had been cut short (so it never counts
towards exhausting the tree). The result cache holds at most
`CACHE_SIZE` (10,000) test cases, as in Hypothesis, but also at most
`CACHE_CHOICES` (500,000) choices in all; when either is full it is
cleared.

**Why.** Compression is a memory optimization that matters for long-running
tests with large inputs; proptest's tree uses one node per choice, which
is simpler. But a test case that makes thousands of choices adds a node
for nearly every one, and keeps a result of hundreds of kilobytes in the
cache: a fuzzer generating programs (`examples/decl_fuzz`) grew by about
5 MB per test case, 8 GB per worker over 2000 of them, until the
machine ran out of memory. With the bounds it stays near 400 MB however
long it runs. Hypothesis's tests rarely run that many examples that
large; proptest's fuzz loop also clears the tree at 200,000 nodes. The
bounds don't affect small search spaces, whose trees stay far smaller.
Flakiness detection checks the cases Hypothesis checks: choice kind and
constraints, forcedness, a run stopping earlier or later than an earlier
run with the same choices, and a run ending differently (another status,
or a failure in another place), which raises `Flaky: Inconsistent results
from replaying a test case!` with both errors (Hypothesis's
`FlakyReplay`). As in Hypothesis, a test case that failed and then passes
is left to the final replay, which reports it as a flaky *test*. Unlike
Hypothesis, failures whose origin legitimately varies between runs are
also left to the final replay: `DeadlineExceeded`, and a `Timeout` or
`Crash` in a child process (`fork=True`), whose effect can depend on the
heap.

### 2.5 Other engine features

- **The run's limits are Hypothesis's.** Generation gives up on invalid
  test cases once they (with overruns) outnumber 458 + 100 × the valid
  ones, which makes it 99% certain that under 1% are valid. The search
  for more bugs after the first one stops after 10 seconds. With
  `report_multiple_bugs=False`, the smallest failure is shrunk, and
  shrinking may move to a smaller failure of another bug. Shrinking all
  the failures together stops after 300 seconds, with a warning. Three
  differences remain:
  - With several bugs, proptest shrinks them in the order it found
    them. Hypothesis shrinks the smallest first.
  - When the time runs out, proptest doesn't mark the failure it saves
    as shrunk (see 2.7), so the next run shrinks it further. Hypothesis
    ends the whole run at once.
  - The Pareto front's shrinking (below) keeps a 300-second limit of
    its own.
- **Shrinking cut short by `max_shrinks` is reported.** As in
  Hypothesis, the run's exit reason becomes "shrunk example 500 times",
  and `show_statistics` prints it ("Stopped because ..."). proptest also
  adds a line to the failure report, "Shrinking stopped after 500 shrinks
  (Settings.max_shrinks), so this example may not be minimal", and, as
  when the time runs out, doesn't mark the saved failure as shrunk, so
  the next run shrinks it further. Hypothesis says so only in its
  statistics, and replays a saved failure through its usual shrinking
  anyway. At debug verbosity, the shrink pass statistics end with why
  shrinking stopped, when it stopped early (a stall, `max_shrinks` or the
  time limit).
- **The test case size limit is a setting**, `max_test_case_size`
  (after libhegel's `unbounded_choices`). Hypothesis's `BUFFER_SIZE`
  (8192, in the units of its `choice_size`: about 900 floats) is a
  constant. proptest keeps it as the default and the same measure, but a
  test can raise it, or remove it with `None`: NuMojo arrays and program
  generators need more. Everything that depended on the constant follows
  the setting: the `large_base_example` check (half the limit), the
  state machine's rule that stops a program at 80% of it, the replays of
  a counterexample outside the runner, and how many bytes
  `fuzz_one_input` reads. libhegel counts choices instead (2^20 by
  default), and also lifts its limit when `TestCasesTooLarge` is
  suppressed; proptest keeps the two apart, so suppressing
  `data_too_large` only silences the check. A value below 1 is an
  `InvalidArgument`.
- **The early "small examples" phase is ported.** For its first examples
  (up to a tenth of `max_examples`, at most 50) the engine runs the
  simplest completion of a novel prefix, then a random completion limited
  to five times its size, chosen through the tree so it is never a repeat.
  Overruns caused by that limit don't count towards the `data_too_large`
  health check.
- **Targeting is ported**: Hypothesis's schedule (at most half of
  `max_examples` goes to targeting; below 1000 examples, one pass from
  halfway to the end of the run) and its hill climber (`Optimiser`:
  from the last choice back, `find_integer` up and down on integers,
  floats, booleans and byte strings, equal scores accepted if the test
  case doesn't grow, and a span that changed size spliced back in).
  Three differences remain:
  - Byte strings longer than 15 bytes aren't climbed, since proptest
    treats them as an `Int128`.
  - Hypothesis runs the Pareto optimization within its targeting rounds,
    when a round improves nothing. proptest runs it once, after
    generation, where the shrinker it needs is available.
  - The climber reuses a result when the choices it tries already decide
    the test case, as Hypothesis's cache does for any call. proptest's
    other callers that extend a test case still run the test, so that
    the fuzz loop, which counts test calls, always makes progress.
- **The Pareto front is ported** (`internal/pareto.mojo`): with a
  database, the engine keeps an approximate front of non-dominated
  targeted test cases, saves it under the test's key plus `.pareto`,
  replays it in the reuse phase to seed the next run, and at the end of
  the target phase shrinks each member, accepting only shrinks that
  dominate it. Two differences: Hypothesis also compares structural
  coverage *tags*, which proptest doesn't record, and proptest caps the
  Pareto optimization at 10 × `max_examples` test calls. The cap exists
  because competing targets (say, a list's length and its sum) make the
  front hundreds of members long and each shrink costs hundreds of calls;
  Hypothesis bounds this indirectly through its target-phase budget,
  which proptest structures differently.
- **Byte strings favor boundary bytes.** Hypothesis draws each byte of
  a byte string uniformly (its only bias is toward constants scraped
  from the test's module, which proptest has no way to collect). proptest
  makes each byte one of 0x00, 0x01, 0x7F, 0x80, 0xFE and 0xFF with
  probability 1/8, and 5% of byte strings one of them repeated, as
  byte-level fuzzers do: parsers and codecs break at those values (sign
  bits, terminators, all-ones fields), which uniform bytes hit once in
  256 draws each. Shrinking is unaffected; the fuzz loop
  (`FuzzTarget.fuzz`) also mutates single bytes to these values.
- **Integer `weights` are a full distribution.** Hypothesis's integer
  choices take `weights`, a mapping from some values to probabilities
  summing to less than 1, with the rest of the probability spread over
  the whole range. proptest's are a list of probabilities for
  `min_value`, `min_value + 1`, ..., `max_value`, summing to 1, which is
  what `one_of(..., weights=)`, `sampled_from(..., weights=)` and the
  command choice of `commands()` need: each picks an index in a small
  range. Hypothesis's other use, `integers()` favoring its bounds (2, 1, 1
  and 2 in 128 for `min`, `min + 1`, `max - 1`, `max` when both bounds
  are given and more than 128 values apart), is the `bias_bounds` flag of
  an integer choice instead. As in Hypothesis, weights only change how
  values are generated: the simplicity order and the shrinker ignore them,
  and so does the byte reader of `fuzz_one_input` (3.11).

### 2.6 Strings are codepoint lists inside the engine

**What.** String choices are `List[UInt32]` of codepoints, converted to a
`String` by the strategy.

**Why.** Mojo strings are UTF-8 and deliberately don't offer indexing by
character (`len(String)` is a compile error, to force a choice between
bytes, codepoints and graphemes). The shrinker needs to replace, delete and
reorder individual characters, so codepoints are the natural unit. This is
invisible to users.

### 2.7 Database format

**What.** Saved examples are text files with one choice per line, in
`.proptest/examples/<hash of key>/<hash of contents>`. Hypothesis uses a
binary encoding (`choices_to_bytes`) in the same directory layout, plus
secondary and Pareto keys, and supports other backends (Redis, GitHub
artifacts, multiplexed and read-only databases).

**Why.** Compatibility with Hypothesis's databases is pointless (choice
sequences only make sense for the same test), and text is easy to inspect.
The test's key is its source location (`file:line:col` of the `given`
call), since Mojo has no stable function names for closures; moving a test
in its file therefore orphans its saved examples, where Hypothesis keys on
the function's qualified name. Other backends were not needed.

**Reusing a shrunk failure.** As in Hypothesis, when every saved failure
replays exactly, the run neither generates nor shrinks: the failures were
shrunk by the run that saved them. Two differences:

- proptest also requires that the failure be marked as shrunk. Each
  shrunk failure is also saved under the test's key plus `.shrunk`.
  Hypothesis treats anything under its primary key as shrunk, including a
  failure that `fuzz_one_input` saved, so the next ordinary run reports
  it unshrunk. In proptest it's shrunk then, as the fuzzing how-to says.
- proptest still runs the explain phase on a reused failure, so the
  report is the same on every run. Hypothesis skips explaining too, so
  its comments ("or any other generated value") appear only on the run
  that shrank the failure. Explaining costs at most about 500 test calls
  per argument, and usually far fewer.

### 2.8 Shrink passes from Hegel

proptest's shrinker has passes that Hypothesis doesn't, taken from
libhegel, the Rust Conjecture by Hypothesis's developers
(`docs/upstream.md`, items S1-S7).

- **`delete_spans`** (libhegel's pass of the same name). Hypothesis
  deletes at most 5 consecutive choices at a time (`node_program`), so a
  list element or state machine step wider than that, such as a tuple of
  six integers plus the list's continue flag, is never deleted, and
  shrunk examples keep redundant elements. This pass deletes each span
  whole; failing that, it deletes it together with the spanless choices
  up to the next span's start. A one-choice span is instead deleted with
  the spanless choice before it (the continue flag). When a deletion
  fails, it's retried with the first choice after the enclosing span
  moved one step (an integer one down or up, a boolean flipped, a string
  or byte string one shorter): a length or an index drawn after a list
  has to move with the deletion. It runs first (see the pass order
  below). On a list of six-integer tuples
  whose last element must be positive, 20 of 20 seeds now reach a
  single element (10 of 20 before), and with the list's length drawn after
  it, 20 of 20 (1 of 20 before, and without the nudge).
  Differences from libhegel: spans with no choices are skipped (libhegel
  deletes the choice before an empty span), the nudge leaves forced
  choices alone, and it also shortens byte strings. A state machine's
  first step still can't be deleted when the next one would have to draw
  the feature flags it drew; that's the same in Hypothesis and libhegel.
- **`try_shortening_via_increment`** (libhegel's pass of the same name).
  Every Hypothesis pass makes values simpler, but a less simple value can
  make the test case shorter, and so simpler overall: a `one_of` moved to
  a later branch that draws less, or a gate past the threshold that hides
  some draws. For each integer, float or boolean choice, the pass raises
  it one step in simplicity order and, for a bounded integer, to its least
  simple value (a gate has to be jumped past; the other passes then lower
  it to the threshold). The raised test case runs with room for 16 more
  choices, and is kept if what it realizes is simpler. If the raise
  changed the test's path without that, the new path usually needs a
  stale choice of the old one removed, so it's retried with each span,
  then each single choice, starting within 8 choices after the raised one,
  deleted. These candidates sort above the target, so they skip the
  shrinker's usual "is it simpler?" filter before running, and only the
  result is compared. It runs last, as in libhegel. On a `one_of` of a
  summed pair and a single integer, and on a gate in [0, 99] that hides a
  list below 50, 18 of 20 seeds reached the shorter shape before and 20
  of 20 now. Like libhegel's, it deletes one stale span or choice, so a
  branch needing two deletions (a summed triple) isn't reached. Unlike
  libhegel's, it raises floats and unbounded integers only one step:
  libhegel also jumps a float to its largest index, and its integers
  always have bounds (their type's), but proptest's float order has no
  cheap largest index under constraints, and an integer drawn without
  bounds has no largest value. Strings and byte strings aren't raised,
  as in libhegel.
- **Equal integers that won't move together are retried in subgroups**
  (libhegel's `shrink_stalled_duplicate_subgroups`). Hypothesis's
  `minimize_duplicated_choices` shrinks every choice holding the same
  value at once, which stalls when an unrelated choice holds that value
  by coincidence. With x, y and z required equal and at least 5, and a
  tag at least 7, shrinking from 60s ends at 7, 7, 7, 7: the four can't
  go below 7 together, and no pair can move alone. When an integer group
  doesn't move, proptest now retries it split by the members'
  constraints, and a subgroup of 3 to 8 with each member left out in
  turn; that reaches 5, 7, 5, 5. Like libhegel, only integer groups are
  retried.
- **`lower_and_bump`** (libhegel's pass of the same name). A coupling
  like `a * k >= 1000` stalls Hypothesis's passes: `a` can't be lowered
  unless `k` rises, often far, and `redistribute_numeric_pairs` only
  moves value between two numbers keeping their sum. With `a` and `k` in
  [0, 1000], `find` stopped with `a` between 2 and 28 in all 20 seeds
  tried. This pass lowers an integer, float or boolean (to its simplest
  value, or one step) while raising one of the next three choices: one,
  two or four steps; failing that, to the indices 2^k - 1 and 2^k for
  k < 8; or to its least simple value, the one surest to keep the
  property, which the other passes then lower. Every seed now reaches
  a = 1, k = 1000, with or without a choice between the two. Unlike
  libhegel's, it doesn't also try the lowering alone (with a descent) or
  with every later choice zeroed, which `minimize_individual_choices`
  and `try_trivial_spans` already do, and floats and unbounded integers
  have no least simple value to jump to. It also gives up its turn once
  it shrinks the target, as `mutate_and_shrink` does (libhegel runs each
  pass as one sweep per round, so the question doesn't arise there).
  Each of its shrinks lowers a choice by one step at most, so keeping
  its turn let it creep: in a model-based test whose shrinking reached
  `[insert_many(0, 968, 3), range(...)]`, it lowered `count` one step
  per shrink until `max_shrinks` (500) ran out, where
  `minimize_individual_choices`, given a turn, takes it to 1 in a few
  calls. Over 60 seeds of that test (a sorted set whose `range()`
  includes an excluded end), 10 stopped with `count` near 500 before
  and 1 after, at a real local minimum (`tests/test_commands.mojo`,
  `test_lower_and_bump_does_not_creep_to_max_shrinks`).
- **`mutate_and_shrink`** (libhegel's pass of the same name). Switching
  a branch can need several later choices changed at once, which no
  other pass does: with `k` in [0, 3] choosing whether `x` is drawn from
  [0, 10] (k = 3) or [0, 1000], and a failure when k = 3 or x >= 500,
  14 of 20 seeds stopped at k = 3, x = 0, since a lower `k` replays `x`
  in the wider range, where it passes. For test cases of at most 32
  choices, this pass moves each integer, float or boolean choice up to
  five steps either way and replays the rest. If the test then draws as
  many choices, but one after the moved one of another kind or under
  other constraints, it took another path, and 32 random continuations
  of the moved choice are run (abandoned after 5 overruns in a row),
  then 3 with each of the next two choices at its second simplest value.
  All 20 seeds now reach k = 0, x = 500. Its scheduling is libhegel's:
  it runs last, a step is a sweep over the whole test case, it gets 6
  sweeps per target, each with new random continuations, and it gives
  up its turn once it shrinks the target. Differences from libhegel: a
  sweep stops at the first shrink (libhegel finishes it, from the old
  target); the pass makes no more test calls than the other passes have
  made in the same shrink, so it at most doubles the cost of shrinking
  (libhegel has no such cap: a state machine's feature-flag probability
  changes the probability of a later boolean, which counts as a new
  path, and in a test whose failing steps sleep 0.3 s the pass made 562
  calls to the other passes' 46, taking the test from 7 s to 113 s;
  capped, 10 s); like libhegel's stall guard, it skips its runs once
  they would reach the stall limit, where in proptest the limit would
  end shrinking; and it doesn't run in `parallel_step`, whose processes
  would draw the same continuations, or when shrinking the Pareto
  front. It doesn't help the Die Hard case (2.1): from the 8-step
  solution, the 6-step one needs five specific moves after the first,
  which random continuations almost never draw (12 of 100 seeds report
  8 steps, with or without the pass).
- **Pass order.** As in libhegel, the first round runs `delete_spans`,
  then `minimize_duplicated_choices`, then Hypothesis's passes from
  `try_trivial_spans` on, then `lower_and_bump`,
  `try_shortening_via_increment`, and `mutate_and_shrink` last.
  Hypothesis starts with `try_trivial_spans` and runs
  `minimize_duplicated_choices` eighth. Running the duplicates early
  lowers a size drawn twice (a square matrix's rows and columns) while
  the values it governs still vary; in proptest both orders reach the
  minimal matrix, but from sizes 3 to 5 the new one took 45 to 67 shrink
  calls where the old took 59 to 79. After the first round, passes are
  reordered by how well they did, as before.
- **More integer moves** (libhegel's `binary_search_node_towards_zero`).
  Hypothesis's integer shrinker masks high bits, shifts right, and
  subtracts multiples of 2 and 1, so a sparse set of failing values traps
  it: no move lands on another multiple of 6 from 18 or 78, or on another
  multiple of 1000 from 61,000. With `find` over 200 seeds, proptest
  missed the first multiple of 6 in [0, 100] in 142 runs and of 1000 in
  [0, 10^9] in 198 (Hypothesis 6.170.29: 130 and 158). Between the shifts
  and the subtractions, proptest now also divides by 3, 5, 7 and 10, by
  each of the value's prime factors past 7 (trial division up to 1000,
  then the cofactor), and keeps only its trailing zeros in base 10 and 2,
  and it repeats that step until it stops improving (Hypothesis runs it
  once). Both cases now reach the minimum in all 200 runs. The value
  shrunk is the distance from `shrink_towards`, as before.

---

## 3. Features not ported, or ported with changes

### 3.1 Deadlines (ported)

`Settings(deadline=...)` (milliseconds, default 200, `None` to disable)
works as in Hypothesis: an example whose test body takes longer fails with
`DeadlineExceeded`, with 25% grace except on the final replay, and a
failure that doesn't exceed the deadline when replayed is reported as
"unreliable test timings". Time spent drawing data is excluded. The
`too_slow` health check (more than `max(1 s, 5 × deadline)` spent
generating data before ten valid examples) is ported with it.

**Remaining differences.**

- **Stateful tests have a deadline per step.** Each step of a state
  machine (its rule and the invariant checks after it, excluding time
  spent drawing data) must finish within the deadline. Hypothesis instead
  times the whole state-machine run and *subtracts* the time spent in
  rules (`_stateful_run_times`), so in practice rule bodies are never
  subject to its deadline. Per-step deadlines catch a slow operation in
  the system under test, which is what a deadline is for; pass
  `deadline=None` to turn them off.
- **Deadlines are measured per example with a wall clock**, so a test that
  runs a whole nested `find` or `given` per example (as some of proptest's
  own tests do) needs `deadline=None`, as in Hypothesis.

### 3.2 Alternative backends

Hypothesis can replace its random generator with another *provider*, most
notably CrossHair (symbolic execution with an SMT solver). **Why not:**
the providers that exist are Python libraries that execute Python code
symbolically; there is nothing equivalent for Mojo. The provider
abstraction itself is easy (proptest's `Provider` could become a trait),
but without a backend to plug in it would be speculative. **Practical:
the interface yes; useful backends, not today.**

### 3.3 `@reproduce_failure` (ported as a setting)

With `print_blob=True` (or verbose output), a failure report includes a
line like `Settings(reproduce="proptest1:aToxMDAxCg==")`, and running the
test with that setting replays exactly that example: no database, no
search and no shrinking; it raises `DidNotReproduce` if the example no
longer fails.

**Why it differs.** Hypothesis prints a `@reproduce_failure(version, blob)`
decorator to paste above the test. Mojo has no user decorators (1.2), so
it is a setting instead. The blob is the database's text format, base64
encoded (`std.base64`), with a `proptest1:` prefix in place of
Hypothesis's version check: a blob only makes sense for the same test and
strategies, which no version number can guarantee, so proptest just
reports `DidNotReproduce` when they have changed.

### 3.4 The explain phase (argument half ported)

After shrinking, proptest varies each argument of the minimal example
(largest first): first by borrowing the values of other arguments of the
same shape, so that `assert a != b` isn't misreported, then randomly. If 100
variations fail the same way, the argument is marked "or any other
generated value"; one passing variation rules it out. If several arguments
are marked, it checks whether they can vary together and reports the
result, all as in Hypothesis (`Shrinker._explain`). "Arguments" are the
top-level draws: the arguments of `given`, and the draws of a `given_data`
test.

**What isn't ported, and why.**

- **Coverage-based explanations** ("these lines were only run by failing
  examples") need line tracing (`sys.settrace` in Python). Mojo has no
  tracing or coverage hooks at run time.
- **State machines** don't get explanations: their reports print steps,
  not arguments, so the phase is switched off for
  `run_state_machine_as_test`, where it would only cost time (every rule
  argument is a top-level draw).
- Hypothesis skips an argument when a passing test case seen while
  generating or shrinking already settles it (`passing_choice_sequences`):
  one with the same choices before and after the argument. proptest does
  too, looking through the runner's result cache, but it also requires
  the passing test case's own argument span to start and end where the
  differing choices do. Hypothesis's prefix-and-suffix check alone
  matches test cases that varied a later variable-length argument as
  well (many lists end with the same `False`), and so skips arguments
  that really are free. Without the check, random variation rarely
  finds the one value that passes: with `count` passing only at 0, 6 of
  30 seeds marked it "or any other generated value"
  (`test_explain_does_not_mark_an_argument_seen_passing`).

Turn it off with `Phases(explain=False)`.

### 3.5 Type inference: `from_type` (ported at compile time)

`from_type[T]()` resolves a strategy at compile time:

1. a type implementing the `Arbitrary` trait draws itself with its static
   `arbitrary(data)` (Hypothesis's `register_type_strategy`, but attached
   to the type);
2. the standard types have `Arbitrary`-style implementations added by
   struct extensions (`__extension List(...)`): integer and float
   scalars, `Bool`, `String`, `List`, `Optional`, `Set`, `Dict` and
   `Tuple` of one to six elements, each drawing its parameters
   recursively with `from_type`, so they nest to any depth;
3. any other struct is built field by field, recursively, each field in
   its own span (Hypothesis's `builds(Cls)` with every argument inferred).

`build[T](field["name"](strategy), ...)` (from RapidCheck's `gen::build`)
builds a struct field by field like case 3, drawing the named fields from
the given strategies: Hypothesis's `builds(Cls, name=strategy)`. The
names and the strategies' types are checked at compile time, against the
fields rather than an `__init__`'s parameters, for the reason below.

**What differs, and why.**

- **Inference from a test's parameters is `check(prop)`, not `given`**:
  Mojo can't reflect on a function's signature, but overload resolution
  infers the argument types of a closure type parameter
  (`check[A: Drawable, B: Drawable, //, P: def(A, B) raises](f: P)`), and
  each is drawn with `from_type`. This is quickcheck's `Testable` rather
  than Hypothesis's `@given(x=...)`/`builds` inference: there are
  separate overloads for one to six arguments and for properties that
  return `Bool`, and `given` itself still takes explicit strategies.
- **Structs are built from their fields, not their `__init__`**: Mojo can
  reflect on a struct's fields (`reflect[T].field_types()`,
  `field_offset`) but not on its initializers. The struct is allocated
  uninitialized and each field written at its offset, so invariants that
  `__init__` would establish don't hold; such types should implement
  `Arbitrary`.
- **Standard types get their strategies from struct extensions.** Mojo
  can't pattern-match a generic type (`T == List[E]` for an unknown `E`)
  or ask a type for its parameters from outside, but a struct extension
  can add a trait conformance to `List` whose static method sees
  `Self.T` (and `Dict`'s `Self.K`/`Self.V`, a `Tuple`'s `Self.Ts[i]`).
  This is the type-class instance Hypothesis gets from its type registry.
  The extensions implement a private trait rather than `Arbitrary`
  itself, because `Optional` and `Tuple` are only conditionally
  movable: the private trait's draw is generic over the type
  `draw_from_type` asks for (always `Self`, and known to be copyable).
  Earlier versions enumerated 298 supported combinations in a generated
  chain of `comptime if`s, limited to one level of nesting and to pairs
  and triples of common types. Tuples stop at six elements because
  `tuples()` does; `Set` and `Dict` need the default hasher. A field of
  an unsupported type is a compile-time error.
- If drawing a struct is abandoned part-way (the test case overruns or is
  filtered out), the fields written so far are leaked rather than
  destroyed, because a partly initialized struct can't be destroyed
  safely. It's small and only happens for discarded test cases.
- **Constraint types are an addition** (`strategies/constraints.mojo`):
  `Bounded`, `Positive`, `NonNegative`, `NonZero`, `NonEmpty`, `Sorted`,
  `Blind` and `Via` come from QuickCheck's modifiers. In Hypothesis the
  strategy is an argument to `@given`; with `check(prop)` the type is the
  only place left to say "a non-empty list", so the wrappers implement
  `Arbitrary` and carry the constraint in the type. `Via[f]` takes a draw
  function rather than a strategy: a strategy can't be a type parameter
  because the strategy constructors raise, and a struct field whose type
  is a strategy parameter's associated `Value` trips a Mojo 1.3 bug
  ("use of uninitialized value") once the value is non-trivial.

### 3.6 `from_regex` (ported for the common subset)

`from_regex(pattern, fullmatch=False)` supports literals and escapes,
`.`, character classes and ranges, `\d \w \s` and their negations (with
Python's Unicode meanings), groups (capturing, non-capturing, named),
alternation, all quantifiers including lazy and possessive forms, the
anchors `^ $ \A \Z` at the ends of the pattern, and the inline flags
`(?i)` and `(?s)`. As in Hypothesis, unanchored patterns are padded with
arbitrary text unless `fullmatch=True`, and a repeated character class is
drawn as one string choice so it shrinks like text.

**What differs, and why.**

- **Backreferences, lookaround, word boundaries, conditionals, anchors in
  the middle of a pattern, and other flags raise `InvalidArgument`.**
  Hypothesis supports them by generating candidates and then filtering
  with `re.search`/`re.fullmatch`; Mojo has no regex engine to filter
  with. Everything that *is* supported is generated exactly, so no filter
  is needed.
- **proptest has its own parser.** The parser in
  `~/src/mojo/examples/MojoCompileTimeRegex` was designed for
  compile-time matching, with fixed limits (20 alternatives, 20 sequence
  items) and ASCII character classes; generation needs Unicode classes,
  ranges, negation and case folding, so a small runtime parser
  (`strategies/regex.mojo`) was simpler.
- **Byte patterns** (`from_regex(b"...")`, generating `bytes`) aren't
  supported.

### 3.7 Dates and times, emails, IP addresses, UUIDs, fractions, decimals

**Why not:** Mojo's standard library has no date/time, network-address,
UUID, rational or decimal types (`std.time` only measures time). These
strategies generate values *of those types*, so without the types there is
nothing to generate. Strings in those formats (an email address as a
`String`) could be generated with `from_regex` or composites.
**Practical: once such types exist, or as strategies for third-party
types (`decimo` for decimals and big integers).**

### 3.8 NumPy: `proptest_numojo` (ported for NuMojo)

`extras/proptest_numojo` provides `arrays[dtype](shape, elements,
unique=)` with fixed or drawn shapes, `array_shapes(min_dims=, max_dims=,
min_side=, max_side=)` and `from_dtype[dtype]()`, for NuMojo's `NDArray`.

**What differs, and why.**

- **A separate package.** `mojo precompile proptest` compiles every module
  of the package, so a NuMojo module inside proptest would make NuMojo a
  hard dependency. `pixi run test-numojo` uses the Mojo 1.3-patched NuMojo
  vendored by MojoDEC, because the published NuMojo requires Mojo < 1.3.
- **The dtype is a compile-time parameter**, not a strategy
  (Hypothesis's `scalar_dtypes()` and friends): an `NDArray`'s dtype is part
  of its type, so a test's parameter type fixes it.
- **Every element is drawn.** Hypothesis draws only some elements of large
  arrays and fills the rest with a fill value, which is faster; proptest
  draws all of them, which is simpler and shrinks the same. So an array
  of more than about 900 floats needs a larger `max_test_case_size`
  (2.5).
- `broadcastable_shapes`, `mutually_broadcastable_shapes`, `basic_indices`
  and `integer_array_indices` are ported, with three differences:
  `mutually_broadcastable_shapes` takes `num_shapes` but not a gufunc
  `signature` (signature parsing could be added; NuMojo has no gufuncs to
  use it with); `basic_indices` returns a `BasicIndex` value with an
  `apply(array)` method rather than a tuple, and its slices have
  non-negative bounds and positive steps; and `integer_array_indices`
  returns a list of arrays, since NuMojo's integer-array indexing only
  takes one array (for the first dimension).
- **Testing these found two NuMojo 0.12 bugs.** NumPy accepts an
  ellipsis that stands for no dimensions (`a[..., 0, 0, 0]` on a 3-D
  array); NuMojo counts the ellipsis as a dimension and raises "Too many
  indices". And when every dimension is indexed by an integer, NuMojo
  drops new axes: `a[newaxis, 0, 0, 0]` has shape `()` instead of NumPy's
  `(1,)`. `basic_indices` generates both (as Hypothesis's does); the tests
  in `extras/tests` skip them with `assume` and a comment.
- pandas and the array API have no Mojo counterparts.

### 3.9 Unicode categories in `characters()` (ported)

`characters(categories=, exclude_categories=, codec=)` work as in
Hypothesis, including one-letter major categories (`"L"`). The category
table is generated from the Unicode Character Database (Unicode 17.0,
pinned in `pixi.toml`) by `tools/gen_unicode.mojo` and checked in, because
Mojo's standard library has no Unicode category data; Hypothesis builds
the same table at run time from `unicodedata` and caches it on disk.

**What differs, and why.**

- **Surrogates (`Cs`) are never generated**, since UTF-8 can't encode
  them; Python strings can hold them.
- **`codec` accepts only `"ascii"`, `"latin-1"` and `"utf-8"`**: Mojo has
  no codec registry to ask which characters a codec can encode.
- **An empty `categories` list means "no restriction"**, where Hypothesis's
  `categories=()` means "no categories" (only `include_characters`). A Mojo
  list literal can't be passed where an `Optional[List[String]]` is
  expected, so the argument is a plain list and empty is the default.
- The Unicode version is fixed when the table is generated (it's whatever
  `unicodedata` the generating Python had), not the running Python's.

### 3.10 Smaller omissions

- **`deferred()`** (lazily defined, mutually recursive strategies) needs a
  strategy that refers to itself through shared mutable state; with
  `BoxedStrategy` and `ArcPointer` it is possible, but `recursive()` covers
  the common case.
- **`shared()` is ported**, with one difference: without a `key`,
  Hypothesis shares between uses of the same strategy *object*, and Mojo
  values have no identity to key on (copies are separate values). proptest
  keys on the source location of the `shared(...)` call instead, which
  gives the same behavior for the usual `var x = shared(s)` and reuses of
  `x`. Values are kept type-erased on the `ConjectureData`; reading a key
  back as a different type raises an error rather than misbehaving.
- **`one_of` takes `weights=`** (from Rust's `prop_oneof![w => s, ...]`;
  Hypothesis has no weighted `one_of`). The branch is still an integer
  choice in `[0, n)`, so shrinking and the shrinker's alternative-lowering
  pass are unchanged; the weights live in the choice's constraints and
  only bias generation. They are a list of probabilities over the whole
  range, a simplification of Hypothesis's internal `weights` mapping
  (some values to probabilities, the rest uniform), which Hypothesis uses
  for `sampled_from`-like internals rather than in its public API.
  `one_of(s1, ..., s6)` also stores its strategies unboxed, so they need
  not be `Copyable`.
- **`floats(allow_subnormal=False)` moves subnormal bounds inward**, to
  the smallest normal or to zero, and raises `InvalidArgument` when every
  value between the bounds is subnormal. Hypothesis keeps the bounds, and
  its float clamper falls back on them, so `floats(1e-310, 2e-310,
  allow_subnormal=False)` returns `1e-310` instead of raising, and
  `floats(-1e-310, 1e-310, allow_subnormal=False)` returns `-1e-310`,
  never the zero it allows. (Found by the generator-domain contract in
  `tests/test_contracts.mojo`; an entry in `regressions/`.)
- **`fixed_dictionaries`, `frozensets`, `iterables`, `randoms`,
  `slices`, `register_type_strategy`**: Python-specific types
  or behaviors, or (for `fixed_dictionaries`) easy to write with
  `composite`.
- **Statistics are ported as a setting**: `show_statistics=True` prints
  the generate phase's events (Hypothesis's
  `--hypothesis-show-statistics`, without the timing lines). QuickCheck's
  `tabulate` and `cover` add tables and coverage requirements, and
  `check_coverage=Confidence()` checks the requirements with its Wilson
  score test, generating past `max_examples` as needed (giving up after
  100,000 examples, where the observed share decides). Hypothesis has no
  coverage requirements. `cover` and `tabulate` also exist as strategy
  wrappers, because `given` tests have no `ConjectureData` to call them
  on (1.3). PropEr's `measure` (`data.measure(name, x)`, and a `measure`
  strategy wrapper) summarizes numbers by their minimum, median, mean,
  90th percentile and maximum, over passing test cases; past 10,000
  numbers under a name, the quantiles come from a reservoir sample.
  Hypothesis has nothing like it (its statistics report only the
  highest `target` score) (added 2026-12-15, after Ephyra's numeric
  features).
- **`functions()` is ported** as `functions[A](returns)`, returning a
  memoized `Function[A, R]`. Hypothesis's version wraps a signature
  (`like=`) and checks purity; here the argument type is a parameter and
  results are memoized by key, so a function is pure by construction.
  Calls print as a table, `{x->y, ...}`, rather than as the calls noted
  one by one. The argument must be a `KeyElement`. Calling a function
  after its test case has ended raises.
- **Additions from other libraries** (not in Hypothesis): `filter_map`
  and `filter(reason=)`, `subsequence` and `Index`, and `lazy_just`, from
  Rust proptest; `Outcome` results, `expect_failure`, `run_property` and
  the `PolyA`/`PolyB`/`PolyC` test types, from QuickCheck; and from
  RapidCheck, `apply(s1, ..., sN, f)` (Hypothesis's `builds` with a
  function, with the function last as in `given`, because Mojo infers
  parameters in argument order), `sampled_from(..., weights=)` (using the
  same choice weights as `one_of`), `build[T](field["x"](s), ...)` (below,
  3.5), and the `before_minimal_test_case()` breakpoint hook.
- **`Settings(fork=True)` and `Settings(timeout=ms)`** (not in
  Hypothesis; from Rust proptest's `fork` and `timeout`): each test case
  runs in a `fork()`ed child, so crashes and hangs fail test cases instead
  of ending the run, and are shrunk. Python code rarely crashes the
  interpreter, so Hypothesis has no need for this; Mojo code with raw
  pointers often does. Unlike Rust proptest, which records each test
  case's input before running it and restarts a child that dies, the
  child here logs its choices and spans to memory shared with the parent
  as it makes them, so a crash partway through still leaves the parent
  the choices the shrinker needs. Nothing a child logs is trusted: a log
  that is inconsistent (because the test corrupted the child's memory) is
  reported as a crash. A crash's interesting origin is its signal, or its
  exit status (1.8). A memory error can fail differently from run to run,
  so when the final replay of a failure fails with a different origin,
  the report says so and gives the original error (Hypothesis reports the
  new error alone); such a failure may not have been shrunk.
- **A hint when a test case crashes outside fork mode** (not in
  Hypothesis, which has no fork mode): while a test case runs in-process,
  a handler for SIGSEGV, SIGBUS, SIGILL, SIGABRT, SIGFPE and SIGTRAP
  writes which test crashed and the command to rerun it in fork mode with
  the same seed (`PROPTEST_FORK=1 PROPTEST_SEED=n`), then restores the
  handlers it replaced and raises the signal again, so the Mojo runtime
  still prints its stack trace. Nothing is saved to the database: the
  handler makes only async-signal-safe calls, and the rerun with the same
  seed reaches the same test case. Mojo has no globals, so the handler
  finds its message through the stdlib's private `_Global`.
- **`Settings(workers=k)`** (not in Hypothesis; after QuickerCheck,
  Krook et al., IFL 2023): the generate and target phases run in `k`
  `fork()`ed workers, each with a seed drawn from the run's seed and a
  share of `max_examples`. QuickerCheck runs threads and kills the other
  testers when one fails; Mojo doesn't check thread safety and proptest's
  runner state isn't shared, so proptest uses processes, which also
  keep a test's side effects (and crashes) out of the main process. The
  first worker to fail sets a flag in shared memory; the others stop
  after their current test case, or with `report_multiple_bugs` once they
  have made as many calls again as when they saw it (as a single run
  does after its first failure). Each worker sends back its counts,
  statistics, errors, and failures' choice sequences, and the main
  process replays and shrinks the failures. The
  workers keep separate `DataTree`s, so they can repeat each other's
  test cases, and which failure is found first depends on timing.
  Ignored with `check_coverage`, whose stopping rule needs all the test
  cases seen so far.

  Shrinking also uses the `k` processes once the test cases being shrunk
  take 5 ms or more each (below that, forking costs more than it saves):
  `Shrinker.parallel_step` tries one pass at `k` positions at once, each
  in a `fork()`ed child, and keeps what the first of them (in the order
  sequential shrinking takes positions) shrank to. Like QuickerCheck's
  deterministic parallel shrinking, the result doesn't depend on timing;
  unlike it, the unit of work is a whole step (which may make several
  test calls, e.g. a binary search over one choice), not one candidate.
  The parent first tries each position in a dry run that stops at the
  first test case not cached, so only steps that run the test get a
  process. A child logs each test case it runs as `Settings(fork=True)`
  does, so its new target is rebuilt from the log rather than run again.
  Only the longest child's calls count towards the stall limits, which
  bound time. On properties shaped like the compiler fuzzers' (20 ms test
  cases, dozens of choices), 8 processes shrink 1.5 to 2 times faster
  and reach the same result; a test case with one choice (a string, say)
  gains nothing.

  The explain phase, under the same condition, runs its variations `k`
  at a time, each in a `fork()`ed child that reports its outcome (passed,
  failed the same way, or neither) and the argument's choices. The
  parent takes the outcomes in order, exactly as the one-at-a-time loop
  would, so only the extra variations past a deciding one are wasted;
  the random variations come from the parent's generator, drawn before
  each batch. With 8 workers it runs about 7 times faster.
- **Observability output, settings profiles, the pytest plugin, the ghostwriter**: tooling around
  Python's ecosystem. Environment-variable overrides stand in for profiles.
  The one built-in profile that matters outside Python, `ci`, is ported:
  on a CI server (detected from the same variables as `is_in_ci`), or with
  `PROPTEST_PROFILE=ci`, settings left at their defaults get no database,
  no deadline, `print_blob=True` and `too_slow` suppressed. Unlike
  Hypothesis's, it doesn't set `derandomize`: fresh seeds let each CI run
  explore new inputs (the book's CI page recommends them), and the printed
  blob replays a failure without the seed. A `PROPTEST_*` variable wins
  over the profile, and `PROPTEST_PROFILE=default` turns it off.
  A malformed `PROPTEST_*` value raises `InvalidArgument`, as an invalid
  setting does in Hypothesis, instead of being ignored.
- **Health checks**: `filter_too_much`, `data_too_large`,
  `large_base_example` and `too_slow` are ported; `function_scoped_fixture`, `differing_executors`,
  `nested_given` and `return_value` are about pytest or Python semantics.

### 3.11 `fuzz_one_input` (ported as `fuzz_target`)

Hypothesis attaches `fuzz_one_input` to every `@given` test. proptest's
`given` runs immediately, so `fuzz_target(strategies..., test)` takes the
same arguments and returns a `FuzzTarget` with a `fuzz_one_input(bytes)`
method. Mojo can't return a closure-typed value without naming its type,
so the target type-erases the engine's runner (as `BoxedStrategy` does),
and is generic over the type of the test and its strategies, which it
owns, so that a test capturing variables by reference keeps them alive.
The bytes are read as in Hypothesis's `BytestringProvider`
(`internal/bytestring.mojo`): bit-exact integers with rejection,
one-byte booleans, 65-bit floats clamped into range, and a continue byte
before each optional element of a string or byte string; weights and
special values are ignored. The differences:

- **The return value replays.** For a passing test, Hypothesis returns
  the test case's database encoding, which `fuzz_one_input` reads
  differently. proptest returns the bytes that decode to the same
  choices (its own inverse of the reader), so a fuzzer can store them in
  its corpus.
- **Failures are saved under the test's key, not `<key>.secondary`.**
  Hypothesis replays its secondary corpus only when the primary one is
  small; proptest's `given` replays the key it saves to, so a failure
  found by fuzzing is reported by the next ordinary run. As in Hypothesis,
  only failures simpler than the simplest seen so far for their origin
  are saved. The two share a key only if they are given the same
  `database_key`: the defaults are their call sites, where Hypothesis
  uses a digest of the test function.
- **Crashes**: with `fork=True` (3.10) each input runs in a child
  process, so a crash raises from `fuzz_one_input` and is saved instead
  of ending the fuzzer.
- **A built-in fuzz loop.** `FuzzTarget.fuzz(seconds)` has no Hypothesis
  counterpart; the nearest is HypoFuzz, a separate project, which
  measures code coverage. Mojo has no coverage hooks a library can read,
  so proptest's loop measures what the strategies did instead: each
  (parent span label, span label) pair, with its count in AFL's buckets,
  each `event`, and any improved `target` score. A valid test case that
  adds one, or is simpler (`sort_key_less`) than the entry kept for one,
  joins the corpus, saved under `<database_key>.fuzz`; an entry kept for
  no feature or `target` label any more is dropped (libFuzzer's input
  reduction). As in Zest's validity fuzzing (JQF), an invalid test case
  (rejected by `assume` or a filter) joins too if it covers a feature no
  valid one has, as a stepping stone; a valid test case covering the
  feature takes it over, and invalid entries are picked as parents a
  quarter as often. Parents are picked with weight sum(1 / count) over their
  features, the count being how many valid test cases covered the
  feature (a simplified form of libFuzzer's Entropic schedule); an
  entry holding a best `target` score gets an average entry's weight
  more per label. Each
  new test case is either generated fresh (one in ten) or a mutation of
  a corpus entry: Zest's havoc, a geometric number (mean 2) of runs of
  consecutive choices (geometric length, mean 1.5) each redrawn, set to
  a boundary value (0, +-1, the bounds, powers of two near machine-type
  limits, infinities, NaN, subnormals), or, for strings and byte
  strings, with a run of elements (mean 4) overwritten; one mutation in
  ten sets its runs to their simplest choices (Zest zeroes its bytes).
  Zest's means are 8 runs of 4 bytes; a choice is coarser than a byte.
  A mutation that only changes values is replayed by execution index,
  as in Zest's `ExecutionIndexingGuidance` (`internal/exec_index.mojo`):
  each choice is keyed by its path of span labels, with how many
  siblings with the same label came before at each level, and its
  position among its span's own choices. A draw takes the value its key
  had in the mutated parent, or a fresh one if the parent had none, so
  a change to a list's length or a `one_of` branch doesn't shift the
  choices after it onto other draws, as replaying by position does.
  Zest gets the keys from the call stack, by instrumenting bytecode;
  the spans give them to proptest for free. (A chain of six values
  after a list of any length took a median of 3.5k test cases instead
  of 10.8k, over 60 seeds; `pixi run fuzz-bench`.) Zest also splices
  subtrees by key; the span splices below already copy a whole span.
  Half the mutations also splice in a span from another entry with the
  same label, or delete, duplicate, or cut off and redraw a span (these
  are replayed by position).
  `fuzz(guided=False)` generates every test case afresh, as a baseline
  (JQF's blind mode).
  Failures are shrunk and reported as `given` reports them. Without
  coverage, a test that branches on values its strategies don't
  distinguish gets no guidance unless it calls `event` or `target`, or
  uses `traced` values, or records `data.feature(x)` (a cheap,
  string-free `event` that only the fuzz loop reads). `commands()`
  takes an optional `fingerprint` of the model state; each abstract
  state reached, and each (state, command type) pair, is a feature, as
  in state-coverage-guided fuzzing of protocol implementations (AFLNet).
  `data.count(site, n)` adds to a count per site, and the corpus keeps
  the valid test case with the highest count at each site (the simplest
  on a tie), weighted as a `target` scorer is: PerfFuzz's per-edge
  maxima (in JQF), with the test naming its hot spots since the loop
  can't see branch counts. For one site this is close to a `target`
  score; with several, each is pushed to its worst separately (two
  insertion sorts that must both be nearly reversed took a median of
  20k test cases with a count each, 33k with a `target` on the total;
  `pixi run fuzz-bench`).
- **`traced` comparison feedback** (no Hypothesis counterpart). A
  `Traced[T]` (integers or `String`) records the comparisons it takes
  part in, standing in for the comparison instrumentation of AFL++
  (CmpLog) and libFuzzer (`-use_cmp`, `-use_value_profile`), which Mojo
  doesn't offer a library. The fuzz loop uses them for Redqueen's
  input-to-state replacement (a choice equal to the traced value is set
  to the value it was compared with, +-1, or for strings with it
  prefixed or appended) and as features (the closest each comparison
  site came to equality, by bit length of the difference or length of
  the common prefix). Arithmetic on a `Traced` value keeps it traced
  and remembers the invertible steps from the drawn value (add,
  multiply, XOR; affixes for strings), so a comparison of the result
  also records the drawn value against the one that would satisfy it,
  as AFL++'s Redqueen handles simple input-to-state transforms. The
  engine adds the compared-with values (up to
  256) to the constants pool, the runtime counterpart of the constants
  Hypothesis collects from the test's source.
- **Fuzzing dictionaries** (no Hypothesis counterpart).
  `Settings(dictionary=...)` takes tokens, as AFL++ and libFuzzer take
  a dictionary (`load_dictionary` reads their `.dict` format). The fuzz
  loop inserts one to three tokens into strings and byte strings (half
  the time at the end, to build sequences of tokens), writes them over
  part of a value or in its place, and sets integers to the tokens that
  are numbers; generation returns a whole token one time in ten for
  strings, bytes and integers. Hypothesis collects constants from the
  test's source instead, which Mojo can't do at run time.
- **`fuzz_all`**, after HypoFuzz (a separate project from Hypothesis).
  It shares a time budget among fuzz targets in 0.1 s slices, giving
  each to the target with the highest estimated rate of new features:
  one over the test cases since its corpus last grew, over its time per
  test case (HypoFuzz's dashboard tracks "since new coverage"; its
  scheduler's details differ). The time per test case leaves out time
  spent waiting for a CPU (from Linux's `/proc/thread-self/schedstat`),
  so under load a target whose slices run long enough to be preempted
  doesn't look slower than one whose slices don't. One slice in ten is
  random. HypoFuzz runs
  tests from a pytest session in worker processes with a web dashboard;
  `fuzz_all` runs the targets it's given in one process, and raises
  their failures when the time is up. A target's corpus persists across
  `fuzz` calls, and a failed target stops getting slices.
- **A fuzz run with no valid test case raises `Unsatisfiable`**, as
  `given` does; so do `fuzz_all` for such a target and the runner kit's
  `Session.raise_failures()`. Hypothesis's `fuzz_one_input` judges one
  input at a time, so it has no such verdict; without one, a test whose
  `assume` rejects everything would pass however long it was fuzzed.
- No observability output.

---

### 3.12 A runner kit (not in Hypothesis)

Hypothesis's runners (`given`'s engine, HypoFuzz) are fixed loops.
`Session` (`runners.mojo`) exposes their steps so that a runner can be
written in user code, after "Programmable Property-Based Testing"
(Keles et al., ICFP 2026):
- generate a test case afresh, or replay a choice sequence;
- mutate a test case as the fuzz loop does;
- shrink a failure with the integrated shrinker;
- report as `given` does.

The paper reifies properties as data so that runners can handle inputs
of any type. Here every input is already a choice sequence, so the kit
works on those and needs no typed property object. `Session[F]` is
generic over the test's type only to own the test; the engine inside it
stays type-erased. See `docs/runner-kit.md`.

Seed pools (`pools.mojo`) choose which test case such a runner mutates
next: the paper's heap, queue and singleton pools, kept by a utility
function, and `CoveragePool`, the fuzz loop's corpus. The fuzz loop
itself now runs on the kit's steps, with `CoveragePool` as its pool.
Where the pools differ from the paper's Rocq library:
- A seed's energy is the number of unkept mutations it gets (the
  library's revise drops a seed at energy 0, so it gets one more).
- An invalid test case (rejected by `assume` or a filter) is never kept,
  and spends its parent's energy. The library's runner spends it only if
  the discard's feedback isn't useful.
- A FIFO queue drops a seed whose energy runs out. The library's FIFO
  pool keeps it at the front and generates afresh from then on.

`CoveragePool(energy=n)` (and `fuzz(energy=n)`) mutates each corpus
entry it picks `n` times in a row, after the paper's energy schedules.
Neither HypoFuzz nor libFuzzer does this. The default, 1, picks for every
mutation, as before: on `fuzz-bench` and ETNA, no other energy did
better on both (`docs/etna.md`).

### 3.13 Combinatorial thinning (not in Hypothesis)

`thinned(s, candidates, strength)` draws each value from `candidates`
values, picking the one that covers the most combinations not yet
covered in the run. It follows QuickCover (Goldstein et al., ESOP 2021),
by way of "Programmable Property-Based Testing" (Keles et al., ICFP
2026), which makes it a runner. Here it is a strategy, and it differs
from QuickCover:
- The candidates are drawn on the side, into scratch test cases. The
  test case draws only the value picked, by generating its choices in
  place of random ones. A failure replays and shrinks as without
  thinning, and replaying a test case doesn't thin.
- QuickCover's constructors are a type's; here they are spans, with
  their tag choices (booleans, and integers with at most 16 values). A
  tag that is the only choice of a child span with another label counts
  toward the parent.
- A value's descriptions are its paths of 1 to `strength` constructors,
  not only those of exactly `strength`.
See `docs/thinning.md`.

### 3.14 Value-level shrinking (not in Hypothesis)

`with_shrinker(s, f)` gives a strategy's values a shrink function, as
QuickCheck's `shrink` and Hedgehog's `Gen.shrink` do; Hypothesis has
only integrated shrinking. It comes from "Programmable Property-Based
Testing" (Keles et al., ICFP 2026), whose runners can use an external
shrinker instead of an integrated one. Here the two are combined:
- The integrated shrinker runs first, then `Shrinker.shrink_values`
  takes QuickCheck-style greedy steps: the first candidate that fails
  with the same origin replaces the value.
- A step is recorded in the choices, as a boolean (generated false with
  probability 1 - 10^-18) and a candidate index, so the shrunk value
  replays and is saved to the database like any failure. Its choices
  sort above the integrated shrinker's result, so the report keeps the
  shrinker's target when it holds a step, rather than the simplest
  choices seen for the origin.
- The steps count toward `max_shrinks` and the shrinking time limit.
- An error the shrink function raises marks the test case invalid, so
  the step isn't taken, and the report notes it. As a test failure, it
  would be reported as another bug or, since errors without a location
  share one origin, replace the test's own failure (Ephyra's
  `shrinker_panicked` warning handles the same bug).
- `check_shrinker(s, f, valid)` tests a shrink function, after Ephyra's
  `check_shrinker` and `ephyra check`: values and candidates are valid,
  no candidate equals its input, and the chain of first candidates ends
  within 1000 steps without a cycle (Brent's cycle detection, so values
  need only be `Equatable`). It runs as a `given` property, so its
  counterexample shrinks through the strategy's choices and is always
  one of the strategy's values (Ephyra's checkers once shrank with the
  hook under test and reported values outside the support).
See `docs/value-shrinking.md`.

## 4. What is practical to port

Grouped by what stands in the way.

**Blocked by Mojo today** (revisit when the language changes):

| Feature | Waiting for |
| --- | --- |
| `s.map(f)` methods | the default-method/associated-type closure bug (1.1) |
| `@rule`, `@composite`, `@reproduce_failure` syntax | user-defined decorators (1.2) |
| Automatic rule discovery | method reflection (1.2) |
| Free-function `note`/`event`/`target` | globals or context variables (1.3) |
| Recursive data types in tests and examples | self-referential structs (1.7) |
| Location-based bug identity for all errors | raise locations on `Error` (1.8) |
| Big integers | a bigint in the stdlib, or `decimo` on Mojo 1.3 (1.9) |

**Ported since this document was first written:**

- From the "practical now, small" list: deadlines and the `too_slow`
  health check (3.1), the `reproduce=` setting (3.3), flaky-strategy
  detection (2.4), the small-examples phase (2.5), `shared()` (3.10),
  `given`/`tuples` for up to six strategies (1.4), and the case-mapping
  half of `normalize_unicode_chars` (2.2).
- From the "practical now, moderate" list: `from_type[T]()` (3.5),
  `from_regex` (3.6), the NuMojo package (3.8), Unicode categories (3.9),
  the argument half of the explain phase (3.4), step-wise shrink-pass
  scheduling (2.1) and the Pareto front (2.5).
- From the remaining small items: the NuMojo index and broadcasting
  strategies (3.8), nested containers and tuples in `from_type` (3.5), the
  decomposition half of `normalize_unicode_chars` (2.2), and deadlines for
  stateful steps (3.1).
- From [ideas.md](ideas.md): type-directed `check(prop)` (3.5), which
  turned out not to need signature reflection, constraint types (3.5),
  typed state machines (1.2), unboxed, weighted `one_of` (3.10),
  statistics with coverage checking (3.10), move-only values (1.6),
  `functions()` (3.10), and the smaller additions listed there; and
  from RapidCheck, model-based testing with commands (1.2).

Nothing practical-and-small is left; what remains is either blocked by
Mojo (above) or of doubtful value (below).

**Possible but not obviously worth it:**

- `widen_to_span_with_recorded_value` (2.2): inversion would be a new
  method every strategy must implement.
- A pluggable provider interface (3.2), until there is a backend to use it.
- Hypothesis-compatible database formats and backends (2.7).
