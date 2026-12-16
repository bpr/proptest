# The API at a glance

A compact list of what you write tests with, for people and coding
agents. The other reference pages give each name in full. Names not
listed here usually don't exist: see [Names that do not
exist](#names-that-do-not-exist), and [Mojo that models get
wrong](#mojo-that-models-get-wrong) for the language.

## A test file

```mojo
from std.testing import TestSuite, assert_equal
from proptest import given, integers, lists


def test_reversing_twice_gives_the_list_back() raises:
    def prop(xs: List[Int]) raises:
        var ys = xs.copy()
        ys.reverse()
        ys.reverse()
        assert_equal(ys, xs)

    given(lists(integers()), prop)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
```

The test is a nested `def` whose parameters have the strategies' value
types; `given` takes up to six strategies, then the test, then an
optional `Settings`. Run the file with `mojo run -I path/to/proptest
tests/test_x.mojo`.

## Running tests

| Call | Does |
|---|---|
| `given(s1, ..., test, settings)` | Runs `test` on values from the strategies; raises a report of the shrunk failure. |
| `check(prop, settings)` | The same, with each argument from `from_type`; `prop` may return `Bool` or `Outcome`. |
| `given_data(test, settings)` | `test(mut data)` draws as it goes: `data.draw(strategy, "label")`. |
| `check_examples(examples, test)` | Runs `test` on explicit examples. |
| `run_state_machine_as_test[M](settings)` | Runs a `StateMachine` (rules, invariants). |
| `check_commands[*Cs](model, settings)` | Model-based testing with `Command` types `Cs`. |
| `fuzz_target(s1, ..., test, settings).fuzz(seconds)` | A coverage-guided fuzz loop over the same test. |
| `find(strategy, condition)` | The simplest value satisfying `condition`. |
| `example(strategy)` | One random value, for exploring; not in tests. |
| `check_shrinker(strategy, shrink, valid)` | Tests a shrink function for `with_shrinker`. |

## Inside a test

| Call | Does |
|---|---|
| `assert_equal`, `assert_true`, ... (`std.testing`) | Fail with the place they were called, which tells bugs apart. |
| `fail(msg)` | Fail with `msg`, also recording the place. |
| `data.signature(name)`, `fail(msg, signature=name)`, `with_signature(name, e)` | Name a failure: failures are then told apart by name, not by place. |
| `assume(condition)` | Discard the test case if `condition` is false. |
| `data.draw(s, "label")` | Draw a value (in `given_data`, `composite`, rules). |
| `data.note(msg)` | A line in the report of the shrunk failure. |
| `data.event(label)`, `data.tabulate(table, value)`, `data.measure(name, x)` | Statistics (`Settings(show_statistics=True)`). |
| `data.cover(percent, condition, label)` | A share of test cases that must meet `condition`. |
| `data.target(score, label)` | A score for the search to maximize. |

## Strategies

| Kind | Names |
|---|---|
| Numbers | `integers(lo, hi)`, `integers_of[DType.uint8](lo, hi)`, `floats(lo, hi, allow_nan=, allow_infinity=)`, `floats32(...)`, `booleans()` |
| Text and bytes | `text(alphabet, min_size=, max_size=)`, `characters(...)`, `from_regex(pattern, fullmatch=)`, `binary(min_size=, max_size=)` |
| Collections | `lists(s, min_size=, max_size=)`, `unique_lists(s)`, `unique_lists_by(s, key)`, `sets(s)`, `dictionaries(ks, vs)`, `tuples(s1, ..., s6)`, `optionals(s)` |
| Choosing | `just(v)`, `lazy_just(f)`, `sampled_from(list, weights=)`, `one_of(s1, ..., s6)`, `one_of(list_of_boxed)`, `permutations(list)`, `subsequence(list)` |
| Transforming | `map(s, f)`, `apply(s1, ..., f)`, `filter(s, pred)`, `filter_map(s, f)`, `flatmap(s, f)`, `composite(f)`, `recursive(base, extend)`, `shared(s)`, `boxed(s)` |
| Types | `from_type[T]()`, `build[T](field["name"](s), ...)`, `Arbitrary` (implement it on your type), constraint types (`Positive[Int]`, `NonEmpty[...]`, `Bounded[...]`, ...), `functions[A](returns)` |
| Statistics | `cover(s, percent, label, condition)`, `tabulate(s, table, key)`, `measure(s, name, f)` |
| Search | `thinned(s)` (fewer runs of expensive tests), `with_shrinker(s, f)`, `traced(s)` (fuzzing) |
| State | `commands(model)`, `StateMachine`, `TypedStateMachine`, `Bundle[T]` |

Combinators are free functions: `map(integers(), f)`, never
`integers().map(f)`. `f` is a `def`, which may be nested and capture
variables.

```mojo
from proptest import (
    ConjectureData,
    Settings,
    booleans,
    composite,
    filter,
    floats,
    given_data,
    integers,
    just,
    lists,
    map,
    one_of,
    optionals,
    sampled_from,
    text,
    tuples,
)


def double(x: Int) -> Int:
    return 2 * x


def nonempty(s: String) -> Bool:
    return s.byte_length() > 0


def point(mut data: ConjectureData) raises -> Tuple[Int, Int]:
    var x = data.draw(integers(0, 10), "x")
    var y = data.draw(integers(x, 10), "y")  # depends on x
    return (x, y)


def test(mut data: ConjectureData) raises:
    var even = data.draw(map(integers(0, 50), double), "even")
    var word = data.draw(filter(text(max_size=8), nonempty), "word")
    var xs = data.draw(lists(integers(), min_size=1, max_size=10), "xs")
    var color = data.draw(sampled_from([String("red"), String("blue")]))
    var digit = data.draw(one_of(just(0), integers(1, 9)), "digit")
    var pair = data.draw(tuples(booleans(), floats(0.0, 1.0)), "pair")
    var maybe = data.draw(optionals(integers()), "maybe")
    var p = data.draw(composite(point), "point")
    if even % 2 != 0 or word.byte_length() == 0 or len(xs) == 0:
        raise Error("unreachable")
    _ = color
    _ = digit
    _ = pair
    _ = maybe
    _ = p


def main() raises:
    given_data(test, Settings(database=None))
```

## Settings

`Settings(...)` is the last argument of `given` and the others. Its
fields: `max_examples`, `seed` (a `UInt64`), `derandomize`, `database` (a
directory, or `None`), `deadline` (milliseconds, or `None`), `phases`,
`verbosity`, `report_multiple_bugs`, `suppress_health_check` (a list of
`HealthCheck.filter_too_much`, `data_too_large`, `large_base_example`,
`too_slow`), `stateful_step_count`, `max_shrinks`, `print_blob`,
`reproduce`, `show_statistics`, `check_coverage`, `fork`, `timeout`,
`workers`, `dictionary`, `max_test_case_size`. Environment variables
override them without recompiling: `PROPTEST_MAX_EXAMPLES`,
`PROPTEST_SEED`, `PROPTEST_DATABASE` (`none` disables it),
`PROPTEST_FORK`, `PROPTEST_TIMEOUT`, `PROPTEST_WORKERS`,
`PROPTEST_VERBOSITY`. See [Settings](settings.md).

## Names that do not exist

What other libraries call these, and what to write instead:

| Not in proptest | Write |
|---|---|
| `@given(st.integers())` (a decorator) | `given(integers(), test)`, with the test a nested `def` |
| `st.integers()`, `strategies.lists` | free functions: `integers()`, `lists(...)` |
| `s.map(f)`, `s.filter(p)`, `s.flatmap(f)` | `map(s, f)`, `filter(s, p)`, `flatmap(s, f)` |
| `@composite` | `composite(f)`, with `f(mut data) raises -> T` |
| `st.data()` | `given_data(test)` |
| `builds(T, ...)`, `register_type_strategy` | `build[T](field["name"](s), ...)`, `from_type[T]()`, or implement `Arbitrary` |
| `none()`, `nothing()`, `fixed_dictionaries`, `frozensets`, `iterables` | `optionals(s)`, `tuples`, `build`, `sets`, `lists` |
| `uuids`, `datetimes`, `emails`, `decimals`, `fractions`, `ip_addresses` | none: build them from `integers`, `text` or `from_regex` |
| `@example(x)` | `check_examples(examples, test)` |
| `@settings(...)`, `@seed(n)`, `@reproduce_failure` | `Settings(...)`, `Settings(seed=UInt64(n))`, `Settings(reproduce=blob)` |
| free `note()`, `event()`, `target()`, `reject()` | `data.note`, `data.event`, `data.target`; `assume(False)` |
| `RuleBasedStateMachine`, `@rule`, `@invariant`, `@initialize` | a struct implementing `StateMachine` (`rule_count`, `run_rule`, `check_invariants`, `run_initialize`), or `commands()` |
| `HealthCheck.all()` | list the health checks you suppress |
| Rust: `proptest!`, `prop_assert!`, `prop_oneof!`, `any::<T>()`, `ProptestConfig` | `given`, `std.testing` asserts or `fail`, `one_of`, `from_type[T]()`, `Settings` |
| QuickCheck: `quickcheck(prop)`, `shrink` | `check(prop)`, `with_shrinker(s, f)` |
| A per-test timeout without a child process | `Settings(timeout=ms)`, which forks |

## Mojo that models get wrong

Mojo changes quickly, and models learn older versions. In Mojo 1.3:

| Write | Not |
|---|---|
| `def f(x: Int) raises -> Int:` | `fn` (removed) |
| `comptime N = 3` | `alias N = 3` |
| `comptime for i in range(n):`, `comptime if` | `@parameter for`, `@parameter if` |
| `mut x: Int`, `var s: String`, `out self` | `inout`, `owned`, `borrowed` |
| `String(x)` | `str(x)` |
| `s.byte_length()`, `len(s.codepoints())` | `len(s)` on a `String` |
| `var ys = xs.copy()`, or `xs^` to move | `var ys = xs` for a `List` (not implicitly copyable) |
| `Array[Int, 3](fill=0)` | `InlineArray` |
| `Float64.max_finite` | `Float64.max`, which is infinity |
| `def g(k: Int) raises {mut total} -> Int:` | a capture list before `raises` |
| a variable named anything but `case` | `case`, a keyword (`match`) |

A closure kept after the function that made it returns must capture by
value (`{var x}`): a default capture is a reference.
