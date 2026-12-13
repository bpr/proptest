# ETNA-style benchmarks

`tools/etna/` measures how fast proptest finds bugs, after ETNA ("Etna:
An Evaluation Platform for Property-Based Testing", Shi, Keles, Goldstein
and Lampropoulos, ICFP 2023). Its workloads are ETNA's binary search tree
(BST), red-black tree (RBT) and simply typed lambda calculus (STLC). The
same workloads were used to compare runners in "Programmable
Property-Based Testing" (Keles et al., ICFP 2026).

```sh
pixi run etna check                    # every witness fails with its mutant
pixi run etna run all all 5 10 1       # WORKLOAD STRATEGIES TRIALS BUDGET FIRST_SEED
pixi run etna run rbt typed 10 60 1    # one workload and strategy, ETNA's 60 s budget
pixi run etna run all kit 5 10 1       # the runners written with the kit
pixi run etna run rbt typed-heap:10,typed-fuzz:100 5 10 1
pixi run etna run all bespoke,bespoke+thin 5 10 1 1   # each test costs 1 ms more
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

A strategy is `GENERATOR[+thin[K][xT]][-RUNNER][:ENERGY[:UTILITY]]`;
`STRATEGIES` is a comma-separated list of them, `all` (`bespoke`, `typed`,
`bespoke-fuzz`, `typed-fuzz`) or `kit` (`typed-quick` and the six pools
over `typed`). The runners:

| Runner | What it is |
|---|---|
| (none) | `run_test`, 1000 test cases at a time |
| `fuzz` | the fuzz loop (`FuzzTarget.fuzz`); `ENERGY` (default 1) is how many times in a row its corpus mutates each entry it picks (`fuzz(energy=...)`) |
| `quick` | a QuickCheck loop written with the runner kit: `Session.generate` until a failure (the paper's Fig. 12) |
| `heap`, `fifo`, `filo` | `HeapPool`, `QueuePool`, `QueuePool(lifo=True)`, run by the paper's feedback-guided loop written with the kit (its Fig. 14) |
| `static`, `monotonic`, `resetting` | `SingletonPool`: static, dynamic monotonic and dynamic resetting |

The pools' `ENERGY` defaults to 100, and their `UTILITY` is `size`
(the number of choices: the pool climbs toward larger valid inputs) or
`features` (how many distinct features the test case covered). The
kit's runners are in `tools/etna/etna.mojo` (`pool_loop`, `run_kit`),
about 60 lines; `quick` is `pool_loop` with a pool that keeps nothing.

`+thin` draws the inputs with `thinned` (see `docs/thinning.md`): `K`
candidates (default 8) and strength `T` (default 2). Thinning is for
expensive tests, and ETNA's properties take microseconds, so a sixth
argument, `COST_MS`, makes each run of a property take that much longer
(a busy wait after drawing the inputs, whatever the outcome).

Every trial runs with targeting, shrinking, explaining and the database
turned off, since only time to the first failure counts. `run_test` runs
are 1000 test cases each. The budget is checked between runs (in the
kit's runners, between test cases), never in the test: a test whose
outcome depends on the clock is flaky, and the engine reports it. Runs
restart with a new seed until the budget is spent. The fuzz loop gets
the remaining budget in one call, and a kit runner one session, which
ends early only if it has tried every test case.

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

### Runners written with the kit, and energy schedules

On 2026-12-09, `pixi run etna run all S 5 10 1` was run for each
strategy `S` below, 10 at a time on the 16-core laptop. The load slows
every strategy. For example, `bespoke` now leaves two STLC tasks
unsolved in some trials, which it solved in under 10 s in the run above.
So compare the rows with one another, not with the table above. Each
cell gives the tasks solved in under 0.1 s / 1 s / 10 s and the tasks
left unsolved. The pools use the `size` utility.

| Strategy | `bst` (53) | `rbt` (58) | `stlc` (20) |
|---|---|---|---|
| `typed` (`run_test`) | 47 / 5 / 1 / 0 | 25 / 2 / 2 / 29 | 16 / 4 / 0 / 0 |
| `typed-quick` | 41 / 8 / 2 / 2 | 23 / 4 / 2 / 29 | 16 / 0 / 4 / 0 |
| `typed-heap` | 52 / 1 / 0 / 0 | 30 / 3 / 0 / 25 | 16 / 4 / 0 / 0 |
| `typed-heap:1` | 43 / 8 / 2 / 0 | 25 / 2 / 3 / 28 | 16 / 4 / 0 / 0 |
| `typed-heap:10` | 48 / 5 / 0 / 0 | 29 / 0 / 2 / 27 | 16 / 4 / 0 / 0 |
| `typed-heap:1000` | 50 / 2 / 1 / 0 | 30 / 4 / 3 / **21** | 16 / 4 / 0 / 0 |
| `typed-fifo` | 52 / 1 / 0 / 0 | 30 / 3 / 0 / 25 | 16 / 4 / 0 / 0 |
| `typed-filo` | 52 / 1 / 0 / 0 | 30 / 3 / 0 / 25 | 16 / 4 / 0 / 0 |
| `typed-static` | 50 / 2 / 1 / 0 | 29 / 4 / 1 / 24 | 16 / 0 / 0 / 4 |
| `typed-monotonic` | 46 / 4 / 3 / 0 | 23 / 5 / 1 / 29 | 16 / 4 / 0 / 0 |
| `typed-resetting` | **53** / 0 / 0 / 0 | 32 / 1 / 0 / 25 | 16 / 4 / 0 / 0 |
| `typed-fuzz` (energy 1) | 49 / 4 / 0 / 0 | 27 / 4 / 0 / 27 | 16 / 4 / 0 / 0 |
| `typed-fuzz:10` | 49 / 4 / 0 / 0 | 27 / 4 / 0 / 27 | 16 / 4 / 0 / 0 |
| `typed-fuzz:100` | 48 / 5 / 0 / 0 | 27 / 4 / 1 / 26 | 16 / 4 / 0 / 0 |
| `typed-fuzz:1000` | 48 / 4 / 1 / 0 | 30 / 1 / 1 / 26 | 16 / 4 / 0 / 0 |
| `bespoke` | 53 / 0 / 0 / 0 | 43 / 13 / 2 / 0 | 16 / 0 / 2 / 2 |
| `bespoke-fuzz` (energy 1) | 53 / 0 / 0 / 0 | 45 / 11 / 1 / 1 | 16 / 0 / 4 / 0 |
| `bespoke-fuzz:10` | 53 / 0 / 0 / 0 | 42 / 12 / 3 / 1 | 16 / 0 / 3 / 1 |
| `bespoke-fuzz:100` | 53 / 0 / 0 / 0 | 45 / 8 / 4 / 1 | 16 / 0 / 2 / 2 |
| `bespoke-fuzz:1000` | 53 / 0 / 0 / 0 | 45 / 11 / 1 / 1 | 16 / 0 / 4 / 0 |

What stands out:

- With typed generators, every pool at energy 100 but the monotonic
  singleton beats `run_test` and the fuzz loop on RBT. The heap pool
  gets better as its energy grows: 28, 27, 25 and 21 tasks unsolved at
  energies 1, 10, 100 and 1000. At 1000 it is the only strategy to solve
  `swap_cd` with `DeleteValid` and `DeleteModel` in every trial (3.1 s).
  It also finds `swap_bc` in one trial of four properties
  (`InsertValid`, `InsertModel`, `DeleteInsert`, `InsertDelete`). No
  other typed strategy found the first three in any trial. This agrees with the paper's study, in which
  the heap pool was the only consistent pool. At energy 100, though,
  the resetting singleton and the queues do as well as the heap.
- The pools climb in size among valid test cases only (an invalid test
  case is never kept). On RBT, where almost every typed tree is
  rejected, a long climb from a valid tree is what pays.
- The static singleton never lets go of its seed, so it gets stuck on 4
  STLC tasks.
- `typed-quick`, generation alone, does worse than `run_test`, which
  generates in the same way but also mutates the test cases it has seen
  (Hypothesis's `generate_mutations_from`).
- With a utility of `features` in place of `size`, a one-trial, 3 s run
  of `rbt typed-heap` left the same 25 tasks unsolved, and solved fewer
  of the others in under 0.1 s (26 against 31).

The fuzz loop's energy, on `pixi run fuzz-bench guided all 1 30 E`
(found / 30 and the median number of test cases; for the parsers, the
median number of features covered in 20_000):

| Target | E = 1 | 10 | 100 | 1000 |
|---|---|---|---|---|
| `chain` | 30, 1815 | 30, 1985 | 30, 2849 | 30, 5913 |
| `rare` | 29, 62695 | 29, 37799 | 30, 35492 | 28, 36899 |
| `shifted` | 30, 3242 | 30, 3247 | 30, 3791 | 30, 6903 |
| `checksum` | 29, 20777 | 28, 14882 | 29, 20238 | 29, 32029 |
| `closeness` | 25, 30087 | 24, 45212 | 24, 33812 | 23, 50732 |
| `sort_count` | 30, 10886 | 30, 12500 | 30, 21429 | 7, - |
| `sort_target` | 30, 14522 | 30, 12035 | 30, 15914 | 27, 51288 |
| `two_sorts_count` | 30, 16556 | 30, 23735 | 30, 36330 | 14, - |
| `two_sorts_target` | 30, 37147 | 30, 32731 | 30, 35219 | 26, 79594 |
| `parser` | 41 | 39 | 42 | 16 |
| `parser_nock` | 121 | 135 | 126 | 34 |
| `sort_none` | 0 | 0 | 0 | 0 |

No energy wins on both benchmarks. On ETNA, energies 100 and 1000 solve
one more RBT task than the default, but on `fuzz-bench` 100 is slower on
most targets and 1000 loses bugs and coverage. Energy 10 is mixed on
both. So `fuzz(energy=...)` stays an option, with a default of 1: pick
by feature rarity for every mutation. The corpus's picks already
concentrate on the entries that reach rare features, which is what an
energy schedule is for. The heap pool's case is different: it has no
other way to keep at a seed.

### Thinning

The `+thin` strategies, with each test made 1 ms longer, are compared in
`docs/thinning.md`. In short: with the bespoke generators, thinning
saves test cases, most on STLC (0.38 of them with 32 candidates). With
the typed ones, whose inputs are mostly rejected, it helps only under
`run_test` (BST 0.70; strength 3 solves all 20 STLC tasks), and costs
1.4 to 2.4 times the test cases when every test case is thinned.

### Shrinking

`pixi run etna shrink stlc bespoke|typed 10 10 1` compares the shrunk
sizes of the failures a QuickCheck loop finds, shrunk by the integrated
shrinker alone and with `with_shrinker` and a term shrinker (the
paper's Section 6.4). With the bespoke generator, terms shrink from 27.0
constructors to 10.2 with the integrated shrinker and to 8.8 with
values; with the typed one, from 13.8 to 9.3 and 9.2. Details in
`docs/value-shrinking.md`.

The raw output of these runs isn't kept in the repository; rerun the
commands, redirecting to a file, to see each task's line.
