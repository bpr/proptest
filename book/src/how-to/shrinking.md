# Shrink with a function of your own

proptest shrinks a failing input by shrinking the choices its strategy
made (*integrated shrinking*): simpler choices usually make a simpler
value, and every value tried is one the strategy can make. When simpler
choices don't make simpler values, shrinking stops early. That happens
with a value computed from a number (a seed, a hash), with a generator
that rejects most of what it draws, and with your own notion of size.
`with_shrinker(s, f)` adds a shrink function `f` that proposes simpler
values directly, as QuickCheck's `shrink` does. proptest uses it after
the integrated shrinker has done what it can.

## Add a shrink function

These words are made from a seed, as a data generator seeded with one
number makes them. The integrated shrinker can only make the seed
smaller, which doesn't make the word shorter. The shrink function
removes a letter, or makes one an `a`:

```mojo
from proptest import find, integers, map, with_shrinker


def word(seed: Int) -> String:
    """A word of 3 to 8 letters, made from a seed, as a data generator
    seeded with one number would make it."""
    var out = String()
    var x = seed
    for _ in range(3 + seed % 6):
        x = (x * 1103515245 + 12345) % 2147483648
        out += chr(ord("a") + (x >> 16) % 26)
    return out^


def simpler(w: String) -> List[String]:
    """The word without one of its letters, then with a letter made `a`."""
    var out = List[String]()
    var n = w.byte_length()
    for i in range(n):
        out.append(String(w[byte=:i], w[byte = i + 1 :]))
    for i in range(n):
        if w[byte=i] != "a":
            out.append(String(w[byte=:i], "a", w[byte = i + 1 :]))
    return out^


def has_q(w: String) -> Bool:
    return "q" in w


def main() raises:
    var words = map(integers(0, 1_000_000), word)
    print("integrated:", find(words, has_q))
    print("with simpler:", find(with_shrinker(words.copy(), simpler), has_q))
```

```text
integrated: qmzr
with simpler: q
```

`find`, `given`, `run_test`, the fuzz loop and `Session.shrink` all use
the shrink function.

## Write the shrink function

`f(value)` returns simpler values, most promising first. The shrinker
takes the first one that fails the same way, calls `f` on it, and so on,
until no candidate fails (QuickCheck's greedy shrinking):

- Put the biggest steps first: the empty value, then halves, then small
  changes. Each step costs a test case per candidate tried.
- Make every chain of candidates end. The shrinker stops after
  `Settings.max_shrinks` steps in all (500 by default), but a function
  that returns its argument wastes them.
- The test runs on each candidate as it is: it doesn't go through the
  strategy, so a filter or a `map` doesn't apply to it. Return values
  the strategy could make, or have the test reject the others with
  `assume`. A rejected candidate is just not taken.
- Return an empty list when there is nothing simpler.
- If the function raises, the step isn't taken, and the report of the
  failure ends with a note giving the error: a bug in the shrink
  function is never reported as a failure of the test.

## Check the shrink function

`check_shrinker(strategy, f, valid)` tests a shrink function before you
rely on it (after Ephyra's checker). `valid` says which values the test
can run on. For values from the strategy, it checks that `valid` accepts
the value and each candidate, that no candidate equals its input, and that
taking the first candidate again and again ends, within 1000 steps,
without going round in a cycle. A careless version of `simpler`, without
its check for a letter that is already an `a`, fails:

```mojo
from proptest import Settings, check_shrinker, integers, map
~
~
~def word(seed: Int) -> String:
~    var out = String()
~    var x = seed
~    for _ in range(3 + seed % 6):
~        x = (x * 1103515245 + 12345) % 2147483648
~        out += chr(ord("a") + (x >> 16) % 26)
~    return out^


def careless(w: String) -> List[String]:
    """`simpler` without its check: it also makes an `a` an `a`."""
    var out = List[String]()
    var n = w.byte_length()
    for i in range(n):
        out.append(String(w[byte=:i], w[byte = i + 1 :]))
    for i in range(n):
        out.append(String(w[byte=:i], "a", w[byte = i + 1 :]))
    return out^


def lowercase(w: String) -> Bool:
    for b in w.as_bytes():
        if Int(b) < ord("a") or Int(b) > ord("z"):
            return False
    return True


def main() raises:
    var words = map(integers(0, 1_000_000), word)
    try:
        check_shrinker(words, careless, lowercase, Settings(database=None))
    except e:
        print(e)
```

```text
Falsifying example (check.mojo:34:23):
    given('ase')
At check.mojo:34:23: CandidateEqualsInput: shrink candidate 3 equals its input
```

The example is shrunk as `given` shrinks one, through the strategy's
choices, so it is always a value the strategy makes. An error that `f`
raises is reported the same way. If the test rejects some of the
strategy's values with `assume`, check `filter(strategy, valid)`.

## How it fits with the rest

- The integrated shrinker runs first, then the shrink functions, each
  value in the order the test drew it. The integrated shrinker doesn't
  run again afterwards.
- Each step taken is recorded among the test case's choices: a choice
  that says "take a step" and the index of the candidate taken. So the
  shrunk failure is saved to the example database, and replays without
  shrinking again, like any other. Generation never takes a step.
- Wrap the smallest strategy whose values you can shrink well. For
  `lists(with_shrinker(s, f))`, the integrated shrinker shrinks the
  list, and `f` each element.

On proptest's benchmark of a lambda calculus (after ETNA), failing terms
shrank from 27.0 constructors on average to 10.2 with the integrated
shrinker alone, and to 8.8 with a term shrinker. Where each constructor
is one choice, the integrated shrinker did as well alone (see
`docs/value-shrinking.md` in the repository).
