# Combinatorial thinning

Status: built (2026-12-11): `thinned` in `proptest/strategies/core.mojo`,
the combinations in `proptest/internal/thinning.mojo`, tests in
`tests/test_thinning.mojo`, and a how-to in the book
(`book/src/how-to/thinning.md`). ETNA's `+thin` strategies measure it
(results below).

This is direction 3 of the plan taken from "Programmable Property-Based
Testing" (Keles et al., ICFP 2026). Its combinatorial runner (§2.5) is
QuickCover's *generator thinning* (Goldstein, Hughes, Lampropoulos and
Pierce, "Do Judge a Test by its Cover", ESOP 2021). Each iteration
generates several inputs, keeps the one that covers the most
combinations not yet covered, and runs the test only on that one. It
pays when running the test costs much more than generating its input,
as when testing a compiler.

## The design

Decided 2026-12-11: a strategy combinator,
`thinned(s, candidates=8, strength=2)`, not a runner-level policy. It
works wherever a strategy does (`given`, `run_test`, the fuzz loop and
the runner kit), with no change to any runner.

The paper's runner draws the candidates as separate inputs. Here they
are drawn on the side: each candidate goes into a scratch
`ConjectureData` that nothing records. The test case's own data is then
told to generate the picked candidate's choices (`ConjectureData.prefer`)
in place of random ones, and draws the value as usual. So:

- A test case's choice sequence holds only the chosen input. Replaying
  it reads the choices; it doesn't thin. Shrinking, the database, the
  fuzz loop's mutations and flakiness checks all work as without
  thinning, and cost nothing extra.
- Thinning is a bias on generation, as the provider's constants pool
  is. If the real draw asks for a choice that the preferred value
  doesn't fit (a strategy that depends on more than its choices, such
  as `shared`), the rest of the preference is dropped and the draw goes
  on at random.
- The candidates start with whatever the test case still has to replay
  of its prefix (the engine's novel prefix, a mutation's prefix), so only
  the choices after it are thinned. If the prefix makes the whole draw,
  nothing is thinned. Draws replayed by execution index, read from a
  fuzzer's bytes, or made simplest aren't thinned.

The combinations covered are counted per run, in the runner's
`Constants` (which the provider already shares between test cases). A
picked candidate's combinations count as covered when it is picked.

### Combinations

QuickCover describes a value by its constructors. A t-way description
is a sequence of up to t constructors, each below the one before it, not
necessarily directly: a *sparse path*. proptest sees a value through its
draw, a tree of spans, so a span stands for a constructor. Its *shape*
is its label and the values of its *tag* choices: booleans, and
integers with at most 16 values (a `one_of` index, a "one more
element?" flag, a color).

- A tag counts toward the span it was made in. When it is the only
  choice of a child span with another label (a color drawn with
  `booleans()`), it counts toward that child's parent: it is a field.
- A child span of one tag with its parent's label (an empty tree in a
  recursive generator) is a constructor of its own.
- Spans of one non-tag choice (a key) and empty spans stand for no
  constructor.

So a red-black tree node drawn as `(is_node, is_black, left, key, value,
right)` has the shapes "empty", "black node" and "red node", and
strength 2 covers "a red node below a black one", "a red node below a
red one", and so on. A candidate's score is the number of its paths, of
1 to `strength` shapes, not yet covered. Ties go to the earliest
candidate.

QuickCover counts exactly t-way descriptions. Counting the shorter ones
too gives a shallow value a score, and makes strength 1 mean "new
constructors".

## Results

ETNA (`docs/etna.md`), on 2026-12-11: `pixi run etna run all S 5 10 1 1`
for each strategy `S`, with each run of a property made 1 ms longer, as
for an expensive test. The jobs ran 11 or 5 at a time on a 16-core
laptop. Thinning shows in the number of test cases until the failure,
so the table compares those. For each workload it takes the tasks that
both strategies solved in every trial, and gives the geometric mean of
the ratio of test cases (thinned / not), with the number of tasks that
took fewer and more (by 10%). For `+thin32` and `+thin8x3`, the
comparison is with the same runner unthinned.

| Strategy | `bst` | `rbt` | `stlc` |
|---|---|---|---|
| `bespoke+thin` (`run_test`) | 0.91 (28 fewer / 17 more of 53) | 0.92 (21 / 18 of 44) | 0.72 (9 / 1 of 16) |
| `bespoke+thin32` | 0.89 (30 / 16 of 53) | 0.90 (22 / 17 of 44) | **0.38** (14 / 0 of 16) |
| `bespoke+thin-quick` (kit) | 0.94 (18 / 13 of 53) | 1.00 (15 / 18 of 48) | 0.54 (16 / 0 of 16) |
| `typed+thin` (`run_test`) | 0.70 (33 / 8 of 49) | 1.14 (6 / 13 of 25) | 0.91 (8 / 6 of 16) |
| `typed+thin32` | 0.70 (33 / 8 of 49) | 1.14 (6 / 13 of 25) | 0.95 (2 / 6 of 16) |
| `typed+thin8x3` | 0.70 (33 / 8 of 49) | 1.06 (7 / 10 of 24) | 0.84 (8 / 2 of 16) |
| `typed+thin-quick` (kit) | 1.38 (12 / 26 of 41) | 1.37 (5 / 18 of 23) | 2.37 (0 / 14 of 16) |
| `typed+thin8x3-quick` | 1.40 (12 / 26 of 41) | 1.85 (4 / 19 of 23) | 2.30 (0 / 16 of 16) |

Unsolved tasks, out of 58 RBT and 20 STLC (no strategy left a BST task
unsolved but the typed ones):

| | `bespoke` | `+thin` | `+thin32` | `typed` | `+thin` | `+thin32` | `+thin8x3` |
|---|---|---|---|---|---|---|---|
| `rbt` | 14 | 11 | 11 | 32 | 32 | 32 | 34 |
| `stlc` | 4 | 4 | 4 | 4 | 4 | 4 | **0** |

What stands out:

- With generators that make valid inputs, thinning saves test cases,
  most of all on STLC, whose terms have the most structure: 0.72 of
  the test cases with 8 candidates, 0.38 with 32. On RBT, the bespoke
  generator's inputs are lists of keys, and thinning only varies their
  length. Even so, it leaves 11 tasks unsolved instead of 14.
- With generators that reject most of their inputs (`typed`), thinning
  every test case costs test cases: 1.4 to 2.4 times as many with the
  kit's generate-only loop. The combinations not yet covered are mostly
  in invalid inputs, so thinning picks those. Under `run_test`, which
  thins only the test cases it generates afresh (about one in five; see
  Limits), it still helps on BST (0.70) and STLC (0.84 to 0.95). Strength
  3 under `run_test` solves all 20 STLC tasks, where every other
  strategy leaves 4.
- At 1 ms per test, the extra draws cost little. Without the extra cost
  (`COST_MS` 0), the bespoke strategies save about as many test cases
  (0.91, 0.89 and 0.69 on BST, RBT and STLC). STLC still takes less
  time in all (12 s against 15 s, summed over its tasks' means), but
  RBT takes more (23 s against 7 s): drawing 8 trees costs more than
  checking one.

So `thinned` is for generators that make valid inputs, when the test
is expensive. QuickCover thins such generators too.

## Why not the alternatives

- **Runner-level drafts** (the paper's design): `Session.draft()` would
  run the test only up to a hook marking the end of its draws, and a kit
  runner would draft k test cases and run one. Only custom runners would
  get it, every test would need the hook, and the engine would need a
  draft path that skips the cache and the data tree.
- **Candidates in the test case's choices** (as `_choose_rule` draws
  rules in discarded spans): draw n candidates, then the index of the
  pick. Replay would need the index to be read, not recomputed, and the
  shrinker would be left with candidates it can't delete without
  shifting the pick. Every replay, including the shrinker's, would also
  pay for k draws.

## Limits

- Under `given` and `run_test`, the generate phase also runs mutations
  of earlier test cases (Hypothesis's `generate_mutations_from`), which
  replay a whole choice sequence and so aren't thinned. On a depth-5
  tree, 12 of 60 test cases were generated afresh. Runners that only
  generate (the kit's `Session.generate`, a fuzz loop's fresh test
  cases) thin every test case.

- With `Settings(fork=True)` or `timeout`, each test case runs in a
  child process, so the combinations it covers don't reach the parent.
  Thinning then only avoids repeats within a test case.
- Thinning a generator that rejects most of its inputs (with `assume`
  or `filter`) favors invalid inputs, whose combinations are new.
- Combinations don't record positions: "a negation inside a product"
  is the same whichever operand it is. Adding the child's position to
  each step of a path would tell them apart, at the cost of more
  combinations to cover. Not tried yet.
- A strategy whose draws all go to one-choice spans of non-tag values
  (a list of integers) has little shape: thinning then prefers new
  lengths, and little else.
