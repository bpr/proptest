# Test expensive code with fewer inputs

When each run of a test is expensive (compiling a program, starting a
server, solving a model), you can afford only a few test cases, and
random inputs tend to repeat the same shapes. `thinned(s)` makes each of
those inputs count. It draws several candidates from `s`, and the test
runs on the one that covers the most combinations that no earlier input
in the run has covered. This is *combinatorial thinning*, from
QuickCover ("Do Judge a Test by its Cover", Goldstein et al., ESOP 2021).

## Thin a recursive strategy

These expressions are built from `x`, negation, sums and products. The
bug needs a negation as a product's left operand, which `(-` shows. The
program counts how many of 40 runs of 10 test cases find it, without
thinning and with it:

```mojo
from proptest import (
    BoxedStrategy,
    ConjectureData,
    Phases,
    Settings,
    Verbosity,
    boxed,
    just,
    map,
    one_of,
    recursive,
    run_test,
    thinned,
    tuples,
)


def neg(a: String) -> String:
    return String("-", a)


def add(t: Tuple[String, String]) -> String:
    return String("[", t[0], "+", t[1], "]")


def mul(t: Tuple[String, String]) -> String:
    return String("(", t[0], "*", t[1], ")")


def extend(e: BoxedStrategy[String]) raises -> BoxedStrategy[String]:
    return boxed(
        one_of(
            map(e.copy(), neg),
            map(tuples(e.copy(), e.copy()), add),
            map(tuples(e.copy(), e.copy()), mul),
        )
    )


def runs_that_fail(candidates: Int, strength: Int) raises -> Int:
    var exprs = thinned(
        recursive(just(String("x")), extend, max_leaves=8),
        candidates=candidates,
        strength=strength,
    )

    def prop(mut data: ConjectureData) raises {exprs}:
        var e = data.draw(exprs)
        if "(-" in e:
            raise Error(String("bad: ", e))

    var failed = 0
    for seed in range(1, 41):
        var settings = Settings(
            max_examples=10,
            seed=UInt64(seed),
            database=None,
            phases=Phases(shrink=False, explain=False),
            verbosity=Verbosity.quiet,
        )
        if len(run_test(prop, settings, "expr").errors) > 0:
            failed += 1
    return failed


def main() raises:
    print("not thinned:", runs_that_fail(1, 2))
    print("thinned:", runs_that_fail(8, 2))
    print("32 candidates, strength 3:", runs_that_fail(32, 3))
```

```text
not thinned: 18
thinned: 25
32 candidates, strength 3: 29
```

With `candidates=1` the strategy draws as if it weren't thinned.

## What counts as a combination

`thinned` sees a value through its draw. Each strategy that draws part of
it is a *constructor*, together with the small choices that pick its
variant: a `one_of` branch, a boolean, an integer with at most 16
values. Here the constructors are `x`, negation, sum and product.

A combination is a path of up to `strength` constructors, each drawn
somewhere inside the one before. With the default `strength=2`, "a
negation inside a product" is one combination. The path doesn't say
which operand the negation is, so it is covered as soon as either one
is. With `strength=3`, "a negation inside a product inside a sum" is a
combination too. Higher strengths tell more inputs apart, but are slower
to cover.

## Choose the parameters

- `candidates` (default 8): more candidates find rarer combinations, at
  the cost of drawing each one. Drawing is usually cheap next to an
  expensive test.
- `strength` (default 2): raise it when the bugs you expect need deeper
  nestings, or once the default's combinations are all covered. When
  every candidate's combinations are covered, thinning has nothing left
  to choose: it takes the first candidate.
- Thin a strategy that makes valid inputs. If the test rejects most of
  them (with `assume` or `filter`), the combinations not yet covered
  are mostly in the rejected ones, and thinning picks those: on
  proptest's benchmarks, it then took up to 2.4 times as many test cases.
- Thin the strategy whose structure matters, such as a tree or a
  program. A flat list of numbers has little structure; thinning it
  mostly varies its length.

## What thinning doesn't change

Only fresh generation changes. The candidates are drawn on the side,
and the test case records only the value picked. So a failure is
shrunk, saved and replayed as it would be without thinning, and
replaying it doesn't thin again. The combinations covered are counted
for one run; with `Settings(fork=True)` or `timeout`, each test case
runs in a child process, and its combinations aren't shared.

`given` and `run_test` also try variants of earlier test cases (as
Hypothesis does), which replay choices and so aren't thinned: about one
test case in five is generated afresh and thinned. A loop written with
the [runner kit](runners.md) that only calls `generate()` thins every
test case.

If running the test is cheap, thinning only adds the cost of the extra
draws: generate more test cases instead.
