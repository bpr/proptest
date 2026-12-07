# How many times will proptest run my test?

The short answer is "`max_examples` times", 100 by default. The long
answer has exceptions:

- **fewer**, if proptest exhausts the search space early;
- **more**, if some test cases are rejected (by `assume` or `filter`) or
  too large, since those don't count;
- **more**, under `check_coverage`, until the coverage requirements are
  settled;
- **fewer or more**, if proptest finds a failure.

## Search space exhaustion

proptest never runs an identical test case twice, and it knows when there
are no more to try:

```mojo
from proptest import given, integers

def main() raises:
    var calls = 0

    def prop(n: Int) raises {mut calls}:
        calls += 1

    given(integers(0, 19), prop)
    print(calls)   # 20
```

There are only 20 integers to try, so the test runs 20 times. The same
thing shows up less obviously in the statistics: after the empty list has
been tried once, `lists(...)` never generates it again.

## Rejected test cases

A test case that fails an `assume`, a `filter` (after three tries), or
returns `Outcome.discard()` is *invalid*, and doesn't count towards
`max_examples`:

```mojo
~from std.testing import assert_true, assert_equal
~from proptest import *
def prop(n: Int) raises:
    assume(n % 2 == 0)
~
~def main() raises:
~    given(integers(), prop, Settings(database=None))
```

runs about 200 times to get 100 valid examples. If most test cases are
invalid, the `filter_too_much` health check fails the test.

With that health check suppressed, proptest gives up on finding more
valid examples once it is 99% sure that fewer than 1% of test cases are
valid: when the invalid and overrun test cases outnumber 458 + 100 × the
valid ones. The test passes with the valid examples it found. If there
were none, it fails with `Unsatisfiable`.

## Test cases that are too large

There's a limit on the size of a test case, about one unit per byte of
the values drawn: 8,192 by default, or about 900 floats, set with
`Settings(max_test_case_size=...)`. A test case that hits it is
*overrun*: abandoned, and not counted. Early in a run,
proptest also keeps test cases deliberately small, so that simple bugs are
found with simple inputs, and abandons those that grow too large. Many
overruns fail the `data_too_large` health check.

## Coverage checks

With `Settings(check_coverage=Confidence())`, proptest keeps generating
past `max_examples` until every `cover` requirement is known to hold or
fail, up to 100,000 examples.

## Failing test cases

When proptest finds a failure, it keeps generating for a while, to look
for other bugs: until it has made twice as many calls as when it last
found a new one, at most 1,000 more calls after the first, and for no
more than 10 seconds. With `report_multiple_bugs=False`, or without the
shrink phase, it stops at once. It then runs the test many more times
while shrinking (for at most five minutes in all, after which it warns
that the example may not be minimal), and while explaining the result.
Finally it runs the minimal example once more, to collect its report and
check that the failure is reproducible.
