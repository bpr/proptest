# Ideas from other property-based testing libraries

A survey (2026-11-07) of
[Rust proptest](https://github.com/proptest-rs/proptest),
[Rust quickcheck](https://github.com/BurntSushi/quickcheck) and
[Haskell QuickCheck](https://github.com/nick8325/quickcheck), looking for
ways to make proptest more statically typed and more idiomatic Mojo.

Each item records where the idea comes from, how it maps to Mojo, and a
rough size.

## Adopt

### 1. `check(prop)`: strategies inferred from the property's signature

*Source:* quickcheck's `Testable` (`src/tester.rs:326-412`). The trait is
implemented for `fn(A..H) -> T` with each argument `Arbitrary`, and called
as `quickcheck(prop as fn(T) -> bool)`.

*Mojo:* overloads `check[A: Drawable, B: Drawable, //, F: def(A, B)
raises](f: F)` that call `given(from_type[A](), from_type[B](), f)`. Mojo
infers `A` and `B` from the closure type, so no cast is needed. A second
set of overloads takes properties that return `Bool`. `@always_inline`
with `location=call_location()` makes failures point at the caller.

A probe confirmed it works, including for user structs built by
reflection. Small. **Status: done** (see the README, "Type-directed tests").

### 2. Constraint types

*Source:* QuickCheck's modifiers (`Modifiers.hs`: `Positive`, `NonEmptyList`,
`SortedList`, `Small`, `Blind`, ...), and quickcheck's newtype wrappers.

*Mojo:* small parametric structs implementing `Arbitrary`: `Bounded[lo,
hi]`, `Positive[T]`, `NonNegative[T]`, `NonZero[T]`, `NonEmpty[T]`,
`Sorted[T]`, `Blind[T]` (prints as `<hidden>`), and `Via[S]`, whose value
is drawn from strategy `S`. The constraint then lives in the type, so
`check`, `from_type` and struct fields compose with it automatically.
Conjecture shrinking keeps the invariant for free, because the value is
re-parsed through the same draw. QuickCheck needs shrink filters for this.

The values need a `.value` accessor, since Mojo has no newtype deriving.
Small to medium. **Status: done** (`strategies/constraints.mojo`; see the
README, "Constraint types"). `Via[f]` takes a draw function
`def(mut ConjectureData) raises -> T` rather than a strategy, because
strategy constructors raise and so can't appear in a type.

### 3. Typed state machines

*Source:* Rust's `proptest-state-machine`: `ReferenceStateMachine` /
`StateMachineTest` with `type Transition` (`strategy.rs:45-112`,
`test_runner.rs:19-136`, `examples/state_machine_heap.rs`).

*Mojo:* a trait alongside the current numbered-rule `StateMachine`:

```mojo
trait TypedStateMachine(Movable):
    comptime Transition: Drawable          # an enum or Variant
    def transitions(self, mut data: ConjectureData) raises -> Self.Transition
    def precondition(self, t: Self.Transition) -> Bool    # default True
    def apply(mut self, var t: Self.Transition) raises
    def check_invariants(self) raises
```

The runner draws each transition in a span and prints it through
`Writable`. That removes `rule_count`, `rule_name` and int dispatch, and a
`match` over the transition catches missing or renamed rules at compile
time. Rust spends about 400 lines (`strategy.rs:332-580`) shrinking
transition sequences by hand; Conjecture already does this.

Preconditions on transition values become rejections. Advise building
only valid transitions in `transitions`. Check how well Mojo 1.3 enums
with payloads work here; `Variant` is the fallback. Medium. **Status: done**
(`TypedStateMachine` and `run_typed_state_machine_as_test` in
`stateful.mojo`; see the README, "Typed state machines"). Mojo 1.3 has no
enums or `match`, so dispatch is `isa` on a `Variant` (not checked for
exhaustiveness), though any `Writable` struct works. Rejection
ends the program at that step rather than discarding the test case.

### 4. Recursive `from_type` by extracting element types

*Source:* quickcheck's blanket impls (`impl<A: Arbitrary> Arbitrary for
Vec<A>`, `arbitrary.rs:164-294`), which make nesting to any depth free.

*Mojo (as first proposed):* assuming we can't add conformances to `List`,
`comptime E =
downcast[T, IterableOwned].IteratorOwnedType.Element` followed by `comptime
if T == List[E]` identifies the container, and a probe resolved
`List[List[Pt]]` and `Optional[List[Float32]]`. `draw_from_type` could then
recurse instead of relying on the branches `tools/gen_from_type.py`
generates.

**Status: done, differently.** Struct extensions
(`__extension List(...)`) turned out to be the better tool. They add a
trait conformance to each standard type, with its parameters (`Self.T`,
`Dict`'s `Self.K`/`Self.V`, a `Tuple`'s `Self.Ts[i]`) in scope. That is
quickcheck's blanket impls exactly, and it handles `Dict` and tuples too.
The generator is gone.

### 5. Unboxed `one_of` for a fixed number of alternatives, with weights

*Source:* Rust's `TupleUnion` (`strategy/unions.rs:340-410`) and the weighted
`prop_oneof![w => s, ...]`.

*Mojo:* `OneOf2..OneOf6[S1, S2, ...]` structs, like `Tuples2..6`, requiring
the alternatives to have the same `Value` and dispatching with
`comptime for`. This drops the `Copyable` requirement, the heap allocation
and the indirect call per draw that `BoxedStrategy` costs. `BoxedStrategy`
stays for lists of alternatives and for `recursive`.

Weights would be a weighted index draw that still shrinks toward the
first alternative; `internal/choice.mojo` doesn't support integer weights
yet. Small to medium. **Status: done.** One variadic struct, `Alternatives[*Ss]`,
holding a `Tuple` of the strategies, replaces `OneOf2..OneOf6`.
`one_of(..., weights=[3, 1])` works for two to six strategies and for a
list of boxed ones. The weights are probabilities in the integer choice's
constraints, so the choice is still the index `[0, n)` and the shrinker's
`reduce_each_alternative` pass still recognizes it.

### 6. Coverage requirements and reported events

*Source:* QuickCheck's `label`, `classify`, `tabulate`, `cover` and
`checkCoverage` (`Property.hs:601-799`, `Test.hs:327-352, 666-720`).

*Mojo:* `data.cover(p, cond, label)`, `data.tabulate(key, values)`, and
`Settings(check_coverage=Confidence(certainty=1e9, tolerance=0.9))`. With
the setting, generation continues past `max_examples`. At 100·2^k tests
the runner computes a Wilson score interval: it passes once the lower
bound is at least `tolerance·p`, and fails once the upper bound is below
`p`. This catches generators that silently stop producing the interesting
cases; Hypothesis has nothing like it.

It also fixes a gap: `data.event()` strings are stored
(`internal/data.mojo`) but never counted or reported. Medium. **Status: done**
(`internal/statistics.mojo`; see the README, "Statistics and coverage").
`data.cover(percent, condition, label)` takes a percentage as QuickCheck
does, and the strategy wrappers `cover(s, ...)` and `tabulate(s, ...)`
make both usable from `given` and `check` tests. Statistics count the
generate phase only, and coverage checking gives up after 100,000
examples.

### 7. Non-copyable generated values

*Source:* Rust proptest only requires `Strategy::Value: Debug`
(`strategy/traits.rs:46`), and has `LazyJust` for values that can't be
cloned.

*Mojo:* relax `Drawable` from `Copyable & Writable` to `Movable &
Writable`. The engine rebuilds every value from its choices on replay, so
it never needs to copy one. Only `just`, `sampled_from`, `shared` and
`Bundle` need `Copyable`, through conditional conformance. Add
`lazy_just(f)`.

This lets tests generate owned handles and unique buffers. Truly linear
values (`not Deinitable`) can't be test inputs, because the engine must be
able to destroy the inputs of abandoned examples. Medium: audit how
`given` passes and formats arguments. **Status: done.** `Drawable` is
`Movable & Writable & Deinitable`. `just`, `sampled_from`,
`permutations`, `shared`, `Bundle`, set elements and dictionary keys
require `Copyable`, and the constraint types are `Copyable` only when
what they wrap is. `lazy_just` is added (`tests/test_noncopyable.mojo`).
One limit comes from the stdlib: `List.write_to` copies its elements,
so a list of move-only values can't be a printed test argument.

## Smaller items

All done except the last, as of 2026-11-07:

- **Done:** `filter_map(s, f)` with `f: def(S.Value) raises -> Optional[R]`
  (Rust's `prop_filter_map`).
- **Done:** `filter(s, pred, reason=...)`. The runner counts the reasons
  test cases were rejected, and `filter_too_much` lists the top three
  (Rust's `prop_filter(whence, f)`).
- **Done:** properties passed to `check` may return an `Outcome` (pass,
  discard, or fail with a message), like quickcheck's `TestResult`.
  `Outcome` implements a `Testable` trait that `check` overloads accept.
  `Bool` keeps its own overloads, because a `Bool(Testable)` extension
  wasn't reliably found during overload resolution.
- **Done:** `run_property(strategy, test)` returns a `PropertyResult`: the
  typed, shrunk counterexample, the message, the reproduce blob, and the
  `RunReport` with counts and statistics (QuickCheck's
  `quickCheckResult`). `given` is unchanged rather than rewritten as a
  wrapper; use `tuples` for several arguments.
- **Done:** `subsequence(xs, min_size=, max_size=)` and `Index` (Rust
  `sample.rs`), with `Index.get(len)` scaling a 64-bit draw.
- **Done:** `functions[A](returns)`: memoized `Function[A, R]` values that
  draw each new argument's result from the test case (so they shrink) and
  print as `{x->y, ...}` (QuickCheck's `Fun`, Hypothesis's
  `functions`). A function holds a pointer to its test case's
  `ConjectureData`, guarded by a liveness token that is revoked when the
  data is frozen or destroyed, so calling it after the test case ended
  raises instead of touching freed memory. To show the calls made, `given`
  now formats its arguments after the test runs.
- **Done:** `expect_failure(f)` for negative controls (QuickCheck).
- **Done:** `PolyA` / `PolyB` / `PolyC` (`Poly[tag]`), opaque test types
  (QuickCheck's `Test.QuickCheck.Poly`).
- **Not done:** a typed internal `StopTest` error instead of string
  sentinels. Mojo has typed `raises`, but every property and every
  `data.draw` call in user code raises a plain `Error`, so a typed error
  would have to be converted to `Error` at each boundary and back. That
  costs a conversion and checks nothing statically. Revisit if Mojo adds
  error unions or lets a closure type be generic over its error type.

## Not borrowed, and why

- **Per-value shrinking:** Rust proptest's `ValueTree`, and quickcheck's and
  QuickCheck's `shrink`. Conjecture shrinks the choice sequence, which
  needs no per-type code, keeps invariants, and shrinks through `flatmap`.
- **Workarounds for per-value shrinking:** `prop_ind_flat_map` (identical
  to `flatmap` under Conjecture), `prop_perturb` (its raw RNG can't be
  shrunk), `no_shrink`, `max_flat_map_regens`, and local vs global reject
  limits.
- **A size parameter** (`Gen` size, `sized`, `resize`): Conjecture uses
  average sizes and a buffer budget, and a global size would interfere
  with replay and the database.
- **Macros and attributes** (`quickcheck!`, `#[quickcheck]`,
  `prop_compose!`, `proptest-derive` field attributes): Mojo has no user
  macros. `composite(f)` and `TestSuite` discovery cover the same ground.
- **`Arbitrary` with an associated `Parameters` and `Strategy`**
  (`arbitrary_with`): the associated strategy only matters for ValueTrees,
  and explicit strategies cover parameterization.
- **QuickCheck's monadic and `monadicST` properties:** Mojo code is already
  effectful, and `given_data` is the same thing as `monadicIO`.
- **Generating functions by perturbing the seed** (`CoArbitrary`): needs a
  splittable RNG and doesn't fit choice sequences. The table form above
  does fit.
- **`SBoxedStrategy`** (`Send + Sync`): the runner is single-threaded.
- **Builder-style configuration:** `Settings(...)` keyword arguments plus
  `PROPTEST_*` environment variables already cover it.

# RapidCheck

A second survey (2026-11-08), of the C++ library
[RapidCheck](https://github.com/emil-e/rapidcheck), whose model-based
testing (`rc::state`) follows Erlang QuickCheck. C++ resembles Mojo in
overloading and variadic templates, so several of its APIs translate
directly.

## Adopt

### R1. Model-based testing with commands

*Source:* `rc::state` (`doc/state.md`, `include/rapidcheck/state/`). Each
operation is a struct deriving from `Command<Model, Sut>`, with
`checkPreconditions(model)`, `apply(model)` (the model's next state),
`run(model, sut)` (acts on the system under test and asserts, given the
model's state before the step) and `show`. `gen::execOneOfWithArgs<Put,
Get, Remove>` picks one command type and constructs it from the model;
`gen::commands` generates a whole sequence against the model alone, and
`rc::state::check(model, sut, ...)` runs it inside an ordinary property.

*Mojo:* a `Command` trait with `comptime Model` and `comptime Sut`, a
static `generate(model, data)`, `precondition`, `next_state` and `run`.
`commands[Put, Get, Remove](model)` is a strategy for `Commands[*Cs]`
(a list of `Variant[*Cs]`), dispatched with `comptime for` as in
`Alternatives`. Unlike `TypedStateMachine`:

- the program is generated from the model before the system is touched,
  so it prints as one list of commands, and can be run against two
  implementations;
- `run_commands(model, sut, data)` is called inside a property, so the
  initial state and the system can be generated arguments or fixtures;
- each command carries its own precondition, model update and checks.

RapidCheck re-checks preconditions while shrinking; under Conjecture,
deleting a step regenerates the later commands from the same choices in
the new model state, so that isn't needed. Medium. **Status: done**
(`proptest/commands.mojo`, `tests/test_commands.mojo`; see the README,
"Model-based testing with commands"). `Commands` also has `apply_all` and
`is_valid` (RapidCheck's `applyAll`, `isValidSequence`), and `commands()`
takes `weights=`. A command that draws a value by position in the model
(an existing key, say) couples it to the earlier steps, so deleting a
step can change what it picks and stop shrinking one step short; the
docs suggest drawing directly with a precondition when that is cheap.

### R2. Per-field overrides for `from_type`

*Source:* `gen::build<T>(gen::set(&T::member, gen), ...)`.

*Mojo:* `build[T](field["age"](integers(0, 100)), ...)`: `from_type`
for a struct with some fields drawn from given strategies. Fields are
matched by name at compile time through reflection, so a misspelled field
or a strategy of the wrong type is a compile error. RapidCheck's setter
bindings have no Mojo counterpart. Medium. **Status: done**
(`build`, `field`, `Built` in `strategies/types.mojo`). A misspelled field,
a field given twice, or a strategy of the wrong type fails to compile with
a message naming the field.

### R3. `apply(f, s1, ..., sN)`

*Source:* `gen::apply(callable, gens...)`. Like Hypothesis's `builds`.

*Mojo:* fixed-arity overloads mapping a function of N arguments over N
strategies, instead of `map(tuples(a, b), f)` with a tuple argument.
`gen::construct<T>(gens...)` has no direct port: generic code can't call
an arbitrary `T(a, b)` constructor without a trait. Small. **Status: done**,
as `apply(s1, ..., sN, f)`: the function comes last, as in `given`,
because Mojo infers parameters in argument order, so with `f` first the
strategies' value types aren't known when `f` is checked.

### R4. Weighted `sampled_from`

*Source:* `gen::weightedElement`.

*Mojo:* `sampled_from(values, weights=)`, reusing the integer weights in
the choice constraints added for `one_of`. Small. **Status: done.**

### R5. `before_minimal_test_case()`

*Source:* `rc::beforeMinimalTestCase` (`doc/debugging.md`).

*Mojo:* an empty `@no_inline` function called just before the final
replay of the shrunk example, so a debugger breakpoint on it stops on the
minimal failure only. Tiny. **Status: done**, taking the test's location
for conditional breakpoints; verified to stop once in `mojo-lldb`.

## Already covered

`RC_TAG`/`RC_CLASSIFY` (`event`, `tabulate`, `cover`), `RC_LOG`
(`data.note`), `RC_PRE`/`RC_DISCARD`/`RC_SUCCEED_IF` (`assume`,
`Outcome`), `RC_ASSERT_THROWS` (`assert_raises`), `RC_PARAMS` (`PROPTEST_*`
variables and the reproduce blob), `gen::exec` (`data.draw`,
`composite`), `mapcat`, `maybe`, `lazy`, `weightedOneOf`, `nonEmpty`,
`uniqueBy`, `distinctFrom` (`flatmap`, `optionals`, `recursive`,
`one_of(weights=)`, `NonEmpty`, `unique_lists_by`, `filter`),
non-copyable models (move-only values), and the test-framework macros
(`TestSuite` discovery).

## Not borrowed, and why

- **Assertion expansion** (`RC_ASSERT(a == b)` printing `"foo" ==
  "bar"`): it relies on macros as well as operator overloading. Without
  macros the source text is lost, and `assert_equal` already prints both
  values and the location.
- **`Shrinkable`/`Seq` per-value shrinking, `noShrink`, `shrink(gen, f)`,
  and the size parameter** (`resize`, `scale`, `withSize`): see the
  general list above.
