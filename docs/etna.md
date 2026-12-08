# ETNA-style benchmarks

`tools/etna/` measures how fast proptest finds bugs, after ETNA ("Etna:
An Evaluation Platform for Property-Based Testing", Shi, Keles, Goldstein
and Lampropoulos, ICFP 2023). Its workloads are ETNA's binary search tree
(BST), red-black tree (RBT) and simply typed lambda calculus (STLC). The
same workloads were used to compare runners in "Programmable
Property-Based Testing" (Keles et al., ICFP 2026).

```sh
pixi run etna check                    # every witness fails with its mutant
pixi run etna run all all 5 10 1       # WORKLOAD STRATEGY TRIALS BUDGET FIRST_SEED
pixi run etna run rbt typed 10 60 1    # one workload and strategy, ETNA's 60 s budget
```

## Workloads

A workload is an implementation with numbered mutants: copies of a
function with a bug inserted on purpose, selected by an argument `m`
(`0` is the correct code). A task is a mutant paired with a property
that it breaks.

| Workload | Mutants | Properties | Tasks | Source |
|---|---|---|---|---|
| `bst` | 8 | 18 | 53 | ETNA `workloads/Haskell/BST` |
| `rbt` | 15 | 10 | 58 | ETNA `workloads/Haskell/RBT` |
| `stlc` | 10 | 2 | 20 | ETNA `workloads/Haskell/STLC` |

The code follows the Haskell workloads. The task tables and their
witnesses (inputs known to expose each bug) come from the Racket ports
(`github.com/alpaylan/etna-racket-{bst,rbt,stlc}`, MIT or Apache-2.0),
which the Programmable PBT artifact uses:

- `bst` `union_7`/`UnionValid`: the Racket witness's second tree isn't a
  search tree, so the precondition discards it. It's replaced by one
  that is.
- `rbt` `swap_bc` and `swap_cd` have no witnesses in the Racket port.
  Their 20 tasks run, but `check` skips them.
- The Racket RBT is checked in with its `insert_3` mutant active. It
  also differs from the Haskell code in `redden` and in two mutants.
  The Haskell code is used.

Mojo 1.3 can't declare recursive structs, so trees and terms are
arenas: a `List` of nodes linked by index, with `-1` for an empty tree.
The implementation is functional: it only appends nodes, so a property
can compare an input with its result. Deleting from a red-black tree can
fail (Haskell's `Left`): `delete` returns `None`, and a property that
compares its result is then false, as in Haskell.

`etna check` runs each property on its witness. It must fail with the
task's mutant, and hold or be discarded with the correct code.

## Strategies

Each workload draws a property's inputs in two ways:

- `bespoke`: valid by construction. BST and RBT insert up to 20 random
  key/value pairs (keys and values in 0-40) with the correct `insert`.
  STLC draws a type, then a term of that type (Haskell's `genExactExpr`).
- `typed`: any value of the type, up to depth 5, with every node in a
  span. Inputs that break the precondition (not a search tree, not a
  red-black tree, not well typed) are rejected with `assume`.

A strategy name with `-fuzz` runs the same generator under the fuzz loop
(`FuzzTarget.fuzz`) in place of `run_test`.

Every trial runs with targeting, shrinking, explaining and the database
turned off, since only time to the first failure counts. `run_test` runs
are 1000 test cases each. The budget is checked between runs, never in
the test: a test whose outcome depends on the clock is flaky, and the
engine reports it. Runs restart with a new seed until the budget is
spent. The fuzz loop gets the remaining budget in one call.

## Output

Each task prints one tab-separated line: the workload, the strategy, the
mutant, the property, the trials that found the bug, the mean time per
trial (counting unsolved trials at the budget) and the mean number of
test cases. Each strategy ends with ETNA's buckets: a task is solved in
under 0.1, 1 or 10 seconds or the budget, by mean time, if every trial
found the bug, and unsolved otherwise.

## Results

`pixi run etna run all all 5 10 1` on 2026-12-07 (5 trials, a 10 s
budget, seeds 1-5; a 16-core laptop, one core): tasks solved in under
0.1 s / 1 s / 10 s, and unsolved.

| Workload | bespoke | typed | bespoke-fuzz | typed-fuzz |
|---|---|---|---|---|
| `bst` (53) | 53 / 0 / 0 / 0 | 48 / 5 / 0 / 0 | 53 / 0 / 0 / 0 | 49 / 4 / 0 / 0 |
| `rbt` (58) | 45 / 13 / 0 / 0 | 26 / 1 / 4 / 27 | 47 / 10 / 0 / 1 | 27 / 4 / 0 / 27 |
| `stlc` (20) | 16 / 0 / 4 / 0 | 16 / 4 / 0 / 0 | 16 / 0 / 4 / 0 | 16 / 4 / 0 / 0 |

What stands out:

- Bespoke generators solve everything but one task. That task is
  `rbt` `swap_bc`/`DeletePost` under the fuzz loop, which found it in 4
  of 5 trials. Fresh generation solves it in 0.75 s.
- Typed generators leave 27 `rbt` tasks unsolved. A tree with random
  colors is rarely a red-black tree, so almost every test case is
  rejected. The fuzz loop solves no more tasks outright, but it finds
  some of the bugs more often: 9 of its 27 unsolved tasks were found in
  some trials, against 2 without it.
- In `stlc`, the typed generator beats the bespoke one on
  `shift_var_leq` and `subst_abs_no_shift`: 0.3-0.6 s, against 1.3 s
  (`SinglePreserve`) and 2.7-3.2 s (`MultiPreserve`). Under the fuzz
  loop, the bespoke generator takes 3.1 s on all four.

The raw output is in `build/etna-baseline.txt` after a run that
redirects to it; it isn't kept in the repository.
