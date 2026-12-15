# Value-level shrinking

Status: built (2026-12-12): `with_shrinker` in
`proptest/strategies/core.mojo`, `Shrinker.shrink_values` in
`proptest/internal/shrinker.mojo`, tests in
`tests/test_value_shrinking.mojo`, a how-to in the book
(`book/src/how-to/shrinking.md`), and `etna shrink` with a term shrinker
for STLC (results below).

Added 2026-12-14, after Ephyra (Keles, Datadog, 2026): an error raised
by `f` marks that test case invalid, so the step isn't taken, and the
report of the failure notes it (as a test failure it passed for the
test's own failure, or was reported as another bug); and
`check_shrinker(s, f, valid)` in `proptest/core.mojo` tests a shrink
function (see "Limits").

This is direction 4 of the plan taken from "Programmable Property-Based
Testing" (Keles et al., ICFP 2026). The paper's runners can shrink with
an external, value-level shrinker instead of an integrated one. On
ETNA's System F workload, its external shrinker made failing terms 2.66
times smaller on average, while RackCheck's integrated shrinker made
them 1.04 times smaller: shrinking the randomness doesn't always shrink
the value. Its point is that users should be able to choose.

## Design

`with_shrinker(s, f)`, with `f(value) -> List[value]` (QuickCheck's
`shrink`, Hedgehog's `Gen.shrink`), draws a value from `s` and then a
span of *shrink steps* (labeled `SHRINK_STEPS_LABEL`):

```
loop:
    draw a boolean (true with probability 1e-18): stop if false
    candidates = f(value); stop if empty
    value = candidates[draw an integer in 0 ..< len(candidates)]
```

Generation never takes a step, and `f` isn't called. After the
integrated shrinker, `Shrinker.shrink_values` looks for shrink-step
spans in the target. For each span, the target's choices end it with a
false boolean. A step replaces that boolean with `True, i, False` for
candidate `i = 0, 1, ...`. The first candidate that fails with the same
origin becomes the target, and the same span is tried again. That is
QuickCheck's greedy shrinking, to a fixed point over all the spans.
The first attempt also tells how many candidates there are: the index's
upper bound in the result (none if the span ended after the `True`).

So a value-level shrink is a choice sequence like any other:
- It replays, and it is saved to the database (as shrunk, so the next
  run replays it without shrinking again).
- It works under every runner: `given`, `run_test`, `find`, the fuzz
  loop, and `Session.shrink` and `report` in the kit.
- Spans are numbered in the order they start, and everything before
  the step is unchanged, so a span keeps its number in every candidate.

Its choices sort *above* the integrated shrinker's result (two more
choices per step), so the engine's "simplest failure per origin"
(`runner.interesting`) doesn't take it. `shrink_and_replay` and
`shrink_case` therefore report the shrinker's target when it holds a
step (`Shrinker.took_value_steps`), as they do when the explain phase
commented on it. This also covers a failure replayed from the database:
the explain phase's variations of it are simpler as choices, and would
otherwise replace it.

Limits shared with the integrated shrinker: `max_shrinks` steps in all,
the shrinking time limit, and a stall limit of calls without a step
(counted from the start of the phase).

## Why not the alternatives

- **A hook over choices** (`session.shrink(failure, candidates=f)` with
  `f(failure) -> List[Choices]`, the first plan in `docs/runner-kit.md`):
  a value-level shrinker works on values, and can't name the choices
  that would make one. It would also reach only kit runners.
- **Overriding the value** (the test runs on a value handed in, not
  drawn): nothing could replay or save it. The plan expected this limit;
  recording steps as choices removes it.
- **Running the shrink function first**, or alternating with the
  integrated shrinker: after a step, the integrated shrinker would undo
  it, since deleting a step's choices makes simpler choices.

## Results

`pixi run etna shrink stlc GEN 10 10 1`, on 2026-12-12: for each of
the 20 STLC tasks and 10 seeds, a QuickCheck loop (`Session.generate`)
finds a failure. The integrated shrinker alone (`Session.shrink`) then
shrinks it, and so does a session drawing with `with_shrinker` and a
term shrinker, from the same failure (its choices plus a final `False`).
The term shrinker follows ETNA's Haskell `shrinkExpr`:
- a body or an operand;
- the term with one part shrunk (types to `TBool` or their parts,
  variables toward 0, `#t` to `#f`);
- a beta reduction, if it is smaller.

Size counts the term's constructors, its types' included.

| Generator | Size found | Integrated | (× smaller) | With values | (× smaller) | Calls | Smaller / larger with values |
|---|---|---|---|---|---|---|---|
| `bespoke` | 27.0 | 10.2 | 2.38 | **8.8** | **2.69** | 739 / 773 | 90 / 16 of 200 |
| `typed` | 13.8 | 9.3 | 1.45 | 9.2 | 1.46 | 358 / 456 | 4 / 0 of 200 |

The ratios are geometric means over the failures. Calls are the mean
test cases run to shrink, for the integrated shrinker alone and with
values.

- proptest's integrated shrinker does much better than RackCheck's in
  the paper (2.38 times smaller against 1.04), so a value shrinker has
  less to add. It still helps with the bespoke generator, whose choices
  (sizes, then which constructor among those that fit the type) map to
  terms indirectly. On 4 tasks, every failure shrinks to the size of
  ETNA's witness (7), where the integrated shrinker alone ends at 7.6 or
  7.8 on average.
- With the typed generator, the integrated shrinker already ends near
  the witnesses' size: each constructor is one choice, and simpler
  choices make smaller terms.
- In 16 bespoke failures, shrinking ended larger with values (by 2 to
  4 constructors). The cause is the extra choice, not the steps: in all
  16, shrinking the same failure with a shrink function that offers
  nothing also ends larger than without the extra choice (by 2 to 4).
  With one more choice, the integrated shrinker reaches a different
  local minimum.
- The value phase costs few calls: about 34 more per failure on
  bespoke, and 98 on typed.

## Limits

- A candidate doesn't go through the strategy: the test runs on it as
  it is. A candidate that breaks the strategy's invariants must be
  rejected by the test (`assume`), or it may be reported.
  `check_shrinker(s, f, valid)` tests that the candidates are valid and
  that the chains of first candidates end without a cycle.
- The integrated shrinker doesn't run again after the value steps:
  the steps would be its first deletions.
- A step is QuickCheck's: the first failing candidate, not the
  smallest. An order of candidates that puts big steps first matters.
- With `Settings(fork=True)`, the steps run like any test case, each
  in a child process.
