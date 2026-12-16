# Debug a failing test

proptest's report gives the shrunk input and the error. When that isn't
enough to see the bug, these tools help.

## Replay just the failing example

With `Settings(print_blob=True)`, the report includes a blob:

```text
To reproduce this example, run the test with Settings(reproduce="proptest1:aToxMDEK")
```

Rerun the test with that setting, and proptest runs exactly that example,
once, without searching or shrinking. Add print statements or a debugger,
and you'll see only the failing case.

The example database does nearly the same automatically: the next run of
the test tries the saved failure first. But it then goes on to search and
shrink, so you'll see other test cases too.

## Stop on the minimal example in a debugger

A debugger breakpoint in the test stops on every test case, including the
hundreds that pass and the many tried while shrinking. Instead, set a
breakpoint on `before_minimal_test_case`, which proptest calls just before
the final replay of a shrunk failure (RapidCheck's
`rc::beforeMinimalTestCase`). When it stops there, set the breakpoints you
need in the test, and continue.

```text
$ mojo build -I path/to/proptest -g my_test.mojo -o my_test
$ mojo-lldb my_test
(lldb) breakpoint set -r before_minimal_test_case
(lldb) run
...
* thread #1, stop reason = breakpoint 1.1
    frame #0: my_test`proptest::core::before_minimal_test_case(::String)
(lldb) breakpoint set -f my_test.mojo -l 42
(lldb) continue
```

The function's argument is the test's location, for a conditional
breakpoint when a program has several failing tests.

## When the test crashes

A test that segfaults or aborts takes the run down with it, before
proptest can shrink anything. Run it with `Settings(fork=True)`; see
[Test code that crashes](crashes.md).

## Tell bugs apart

proptest tells bugs apart by where their errors were raised, and shrinks
and reports each one separately (see [How proptest
works](../explanation/how-it-works.md#distinct-failures)). When one
assertion catches several bugs, they look like one, and the report gives
only the simplest. Name the failure instead, by what the input is like:
`data.signature(name)` names any failure that follows it in the test
case. Failures with different names are different bugs, and each is
shrunk without slipping into another.

This sort has two bugs, but they fail the same assertion:

```mojo
from proptest import given_data, lists, integers, ConjectureData, Settings
from std.testing import assert_equal

def my_sort(xs: List[Int]) -> List[Int]:
    var out = xs.copy()
    sort(out)
    var kept = List[Int]()
    for i in range(len(out)):
        if i == 0 or out[i] != out[i - 1]:  # bug: drops duplicates
            kept.append(out[i])
    if len(kept) > 2:
        _ = kept.pop()  # bug: loses the largest of three or more
    return kept^

def main() raises:
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 99)))
        var expected = xs.copy()
        sort(expected)
        var duplicates = False
        for i in range(1, len(expected)):
            duplicates = duplicates or expected[i] == expected[i - 1]
        data.signature("duplicates" if duplicates else "distinct")
        assert_equal(my_sort(xs), expected)

    try:
        given_data(prop, Settings(database=None, seed=UInt64(1)))
    except e:
        print(e)
```

Without the `signature` line, the report shows only `[0, 0]`. With it
(the seed makes the run repeatable; proptest stops looking for more bugs
soon after it finds the first, so another run may find only one):

```text
proptest found 2 distinct failures.

--- Failure 1 of 2 ---
Falsifying example (names.mojo:27:19):
    Draw 1: [0, 1, 2]
Signature "distinct": At names.mojo:24:21: AssertionError: `left == right` comparison failed:
   left: [0, 1]
  right: [0, 1, 2]

--- Failure 2 of 2 ---
Falsifying example (names.mojo:27:19):
    Draw 1: [0, 0]
Signature "duplicates": At names.mojo:24:21: AssertionError: `left == right` comparison failed:
   left: [0]
  right: [0, 0]
```

A name also joins failures: the same name raised in different places is
one bug. That's useful when the same check is written out in several
places, and for plain `raise Error(...)` errors, which have no location
and so would otherwise all count as one bug.

`given` tests have no `data`; name their failures where they are raised:

- `fail(msg, signature="name")` fails with a named error.
- `raise with_signature("name", e)` names an error the test caught, from
  an assertion or from the code under test.

An error that carries its own name keeps it, even after
`data.signature`. Crashes and timeouts in fork mode keep their own
origins (the signal, or the timeout).

## See what the test computed

- **Notes**: in a `given_data` test, `data.note(...)` adds lines to the
  report, printed only for the final example.
- **Labels**: `data.draw(strategy, "name")` names each drawn value in the
  report.
- **Messages**: `std.testing` assertions take a message, and `fail(msg)`
  fails with one.

## See what proptest is doing

`Settings(verbosity=Verbosity.verbose)` (or `PROPTEST_VERBOSITY=verbose`)
prints the counts and seed of each run, the run's statistics, and the
reproduce blob. `Verbosity.debug` also prints every test case (its
status and choices), each successful shrink, and how well each shrink pass
did. That's a lot of output, meant for working on strategies or on
proptest itself.

## Turn off shrinking

If shrinking is slow, or you want to see the input as first found,
`Settings(phases=Phases(shrink=False, explain=False))` reports the first
failure unshrunk.

## Read the explain comments

After shrinking, proptest tries varying each argument of the minimal
example. Arguments that don't affect the failure are marked:

```text
Falsifying example (test.mojo:8:14):
    given(
        11,
        '',  # or any other generated value
        0,  # or any other generated value
    )
    # The test always failed when commented parts were varied together.
```

Here only the first argument matters, which narrows the search for the
cause.
