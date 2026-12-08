# Following Hypothesis and Hegel

proptest takes its engine from Hypothesis and, since December 2026, ideas
from Hegel: a Rust reimplementation of Conjecture by the Hypothesis
developers (`libhegel`, with thin frontends for other languages). This
file records how far each project has been reviewed, how to review
their updates, and the backlog of ideas not yet ported.

A ported idea that departs from Hypothesis still goes in
`differences-from-hypothesis.md`, saying it comes from Hegel.

## Sources

| Project | Repository | Local checkout | Reviewed through |
|---|---|---|---|
| Hypothesis | https://github.com/HypothesisWorks/hypothesis | `~/src/python/hypothesis` (engine in `hypothesis/src/hypothesis/internal/conjecture/`) | `9563f0f2f`, v6.170.28 (2026-12-04) |
| Hegel | https://github.com/hegeldev/hegel | `~/src/rust/hegel` (engine in `libhegel/src/native/`, ABI in `libhegel/include/hegel.h`) | `5f62a970`, libhegel 0.53.3 (2026-12-01) |

Both checkouts are partial clones (`--filter=blob:none`): full history,
file contents fetched on demand.

## Reviewing an update

```sh
cd ~/src/python/hypothesis && git pull -q
git log --format='%h %ad %s' --date=short <reviewed>..HEAD -- hypothesis/src
git diff <reviewed> HEAD -- hypothesis/src/hypothesis/internal/conjecture

cd ~/src/rust/hegel && git pull -q
git log --format='%h %ad %s' --date=short <reviewed>..HEAD -- libhegel/src libhegel/include
git diff <reviewed> HEAD -- libhegel/CHANGELOG.md   # libhegel explains each release here
```

For each change: find proptest's counterpart, decide whether it applies,
and add it to the backlog below (or port it). Then update "Reviewed
through" and add a line to the review log.

Skip in Hegel: the C ABI plumbing, the frontends, and the temporal and
time zone code (dates, zones, tzdata), unless proptest gains those
types. Skip in Hypothesis: Python-only machinery (pytest and unittest
integration, the ghostwriter, `from_type` for Python types,
observability, the scrutineer).

## Review log

- **2026-12-04, Hypothesis** v6.170.15 (`9ab0be61a`, the release
  current when this repository started) to v6.170.28: 31 commits touch
  `hypothesis/src`; nothing to port. `sort_key_lt` (lazy comparison) is
  what `choice.sort_key_less` already does; the `lower_integers_together`
  fix for a non-zero `shrink_towards` was never needed, since proptest's
  pass picks its direction from `shrink_towards`; `shared()` ignoring
  falsy keys can't happen (the key is an `Optional[String]`). The rest is
  Python-specific (debugger exits, module scanning, `randoms()`,
  stateful `TestCase` caching, time zones, typing).
- **2026-12-04, Hegel**: first survey of libhegel 0.53.3's engine
  (run loop, shrinker, nondeterministic tests, generators and printer),
  giving the backlog below.

## Backlog

Status is *todo* unless marked. Effort: small (under a day), medium
(days), large (a week or more). Line numbers are as of the reviewed
commits.

### H. Gaps with Hypothesis

Hypothesis does these and proptest doesn't, without a recorded reason.
They come first.

- **H1. Outcome changes on replay.** *Done 2026-12-04.* Hypothesis's
  `DataTree` stores each conclusion's status and origin and raises
  `FlakyReplay` ("Inconsistent results from replaying a test case") when
  a replay ends differently, except interesting then valid
  (`datatree.py:1170-1184`). proptest's tree now does the same
  (`DataTree.conflict`, raised by `ConjectureRunner.check_flaky`), also
  exempting deadlines, timeouts and crashes (differences 2.4).
- **H2. Bounded integers favor their bounds.** *Done 2026-12-04.* For a
  range wider than 127, Hypothesis weights `start`, `start+1`, `end-1`,
  `end` at 2, 1, 1, 2 in 128 (`strategies/_internal/numbers.py:71-88`).
  proptest's `integers()` and `integers_of()` now do the same when given
  both bounds, through `Constraints.bias_bounds` (differences 2.5).
  Bounds left out default to the type's limits, which aren't favored:
  that's for G1's "interesting values".
- **H3. `recursive()` retries instead of rejecting.** *Done 2026-12-04.*
  Hypothesis redraws when a draw exceeds `max_leaves`, and has
  `min_leaves` (`strategies/_internal/recursive.py:173-194`). proptest's
  `Recursive.do_draw` now does the same, and discards each abandoned
  attempt's span (differences 1.7). See also G2.
- **H4. Don't shrink an exact database replay again.** *Done
  2026-12-04.* When every stored failure replays exactly, Hypothesis
  skips generating and shrinking (`engine.py:1088-1110`, `1650-1655`).
  proptest now does the same (`ConjectureRunner.reused_exact`), but only
  for failures marked as shrunk under `<key>.shrunk`, so one saved by
  `fuzz_one_input` is still shrunk. It keeps the explain phase, so the
  report doesn't change between runs (differences 2.7).
- **H5. Fall back to an enabled rule.** *Done 2026-12-05.* After three
  tries that draw a disabled rule, Hypothesis's filtered `sampled_from`
  picks among the enabled ones
  (`strategies/_internal/strategies.py:830-880`). proptest's
  `_choose_rule` (`stateful.mojo`) now does the same, and discards the
  fallback's draws (differences 1.2). `TypedStateMachine` still ends the
  program after three rejected transitions (`stateful.mojo`, in
  `run_typed_state_machine`): its transitions come from a strategy, so
  there are no rules to enumerate.
- **H6. Run-loop details.** *Done 2026-12-05* (differences 2.5). Small
  each:
  - (a) Give up on invalid test cases by Hypothesis's confidence rule
    (`engine.py:162-171`, `1156-1165`) instead of `1000 + 10 *
    max_examples` (`internal/engine.mojo:718`).
  - (b) Stop looking for more bugs 10 seconds after the first
    (`engine.py:1175-1180`).
  - (c) With `report_multiple_bugs=False`, shrink the smallest failure
    and allow switching to a different bug with a smaller example
    (`engine.py:1719-1732`); proptest shrinks the first found, same bug
    only (`core.mojo:215`, `internal/shrinker.mojo:311-318`).
  - (d) One shrinking time limit for the whole run, with a warning when
    it's hit (`engine.py:775-789`); proptest's 300 s restarts per
    failure and stops silently (`internal/shrinker.mojo:327-330`).
- **H7. Targeting schedule and hill climber.** *Done 2026-12-05*
  (differences 2.5). Hypothesis caps
  targeting at half of `max_examples`, and its climber walks backwards,
  refines with a binary search, accepts equal scores that don't grow the
  test case, and climbs booleans and bytes too (`engine.py:1549-1595`,
  `optimiser.py:62-120`). proptest's can spend several times the budget,
  and only doubles, only improves, and only climbs integers and floats
  (`internal/engine.mojo:865-918`, `1003-1083`). Small to medium.
- **H8. CI profile.** *Done 2026-12-05* (differences, "settings
  profiles"). Hypothesis detects CI and uses a `ci` profile
  (`_settings.py:411`, `1227-1239`). For proptest: no database, no
  deadline, `print_blob`, `too_slow` suppressed, but keep fresh seeds
  (book `how-to/ci.md` recommends them). Also: report malformed
  `PROPTEST_*` values instead of ignoring them (`settings.mojo:294-342`).
  Small.

### G. Generation (from Hegel)

- **G1. Per-test-case value mixtures.** Before each random test case,
  libhegel draws category weights from a Dirichlet: for integers,
  endpoints, small "interesting" values (0..±8, 2^k, 2^k-1, type
  limits), the constants pool, and the ordinary distribution; for
  floats, 17 categories. Most test cases are ordinary and some are
  full of special values, which fixed small rates almost never produce
  (`native/core/mod.rs:41-107`, `core/state.rs:441-505`, `540-600`,
  `838-870`, `1042-1106`). The weights aren't choices, so replay and
  shrinking are unaffected. proptest has fixed rates
  (`internal/provider.mojo:505-592`). Medium; integers first, after H2.
- **G2. Recursion steered toward a target size.** libhegel draws a
  target size (one leaf a quarter of the time, else uniform up to
  `max_leaves`), sets branch probabilities from a branching-process
  model, and retries an attempt that outgrows its budget at half the
  target, up to 9 times (`native/draws/mod.rs:445-858`). A single branch
  probability makes the median tree tiny whatever the budget. Medium;
  after H3.
- **G3. A small alphabet per string.** Part of the time, draw a whole
  string from 1 to 10 codepoints, so repeated-character shapes (`XXY`)
  appear (`core/state.rs:1520-1631`). proptest draws each character
  independently (`internal/provider.mojo:608-631`). Small.
- **G4. Richer float categories**: near ±1 within a few ulps, integer
  and half-integer values, magnitudes whose sum overflows, near
  `sqrt(max)` and `sqrt(min_positive)`, binade edges, non-dyadic values
  such as 0.1, and log-uniform over binades (`core/state.rs:3602-4060`).
  Medium; with G1.
- **G5. Pretty-printed counterexamples.** libhegel's printer
  (`native/printer.rs`, Oppen-style groups that break outermost first)
  and reflow (`native/reflow.rs`, which re-lays out a one-line
  rendering by its brackets and separators without knowing the type).
  proptest prints each value on one line (`strategies/strategy.mojo:69`,
  `core.mojo:386-418`). Since every value is `Writable`, reflow fits.
  Deferred and speculative regions aren't needed (proptest formats after
  the test runs). Medium; then indented blocks for stateful steps.
- **G6. `from_regex(..., alphabet=)`**, as in Hypothesis
  (`strategies/_internal/core.py:907-912`): intersect each class with
  the alphabet. Small. (A regex matcher, which would lift the
  restrictions in differences 3.6, is large: libhegel's `re/` is about
  4,000 lines.)
- **G7. Grammar strings.** libhegel's Lark generation spends a character
  budget top-down, splitting alternatives into those that can grow and
  those that can't (`native/lark/generate.rs`). A generation-only EBNF
  strategy, each decision an ordinary choice, would serve decl_fuzz-like
  generators. Medium to large.
- **G8. Emails, domains, URLs, IP addresses, UUIDs**
  (`native/draws/internet.rs`, `special.rs:793-1006`). Hypothesis's
  `emails()`, `domains()` and `urls()` return plain strings, so the
  reason in differences 3.7 doesn't cover them. Small; low priority.
- **G9. Numeric event values** (`event_value`: count, min, median, mean,
  p90, max; `native/events.rs:28-90`). Small.

### S. Shrinking (from Hegel)

None of these is in Hypothesis. libhegel's `CHANGELOG.md` gives the
motivating example for most.

- **S1. Delete whole spans.** *Done 2026-12-05* (differences 2.8).
  Delete each span; failing that, extend the
  deletion to the next span's start, and retry with the first choice
  after the span nudged (integer ±1, boolean flipped, string one shorter)
  (`shrinker/spans.rs:68-176`). proptest deletes at most 5 consecutive
  choices (`internal/shrinker.mojo:1267-1301`), so a stateful step or
  list element wider than that is never deleted. Small; high value.
- **S2. Shorten by making a choice less simple.** *Done 2026-12-05*
  (differences 2.8). Raise a choice's index
  by 1 or to its maximum, run with room for 16 more choices, then try
  deleting nearby spans; adopt only results that end up smaller
  (`shrinker/index_passes.rs:218-311`, `mod.rs:448-471`). Reaches, for
  example, a later and shorter `one_of` branch. Medium.
- **S3. More integer moves**: *Done 2026-12-06* (differences 2.8).
  Divide the distance by 3, 5, 7, 10 and by
  its prime factors above 7, keep only the trailing power of 10 or 2,
  and repeat until stuck (`shrinker/integers.rs:21-69`, `187-285`).
  libhegel's moves before this matched proptest's `IntegerShrinker.run`
  (`internal/shrinking.mojo:94-109`), and its changelog reports them
  stalling at 78 for "a multiple of 6" and at 61,000 for "a multiple of
  1000". Checked 2026-12-05, and proptest is worse than that report:
  started at 78 (multiples of 6 in [0, 100]) the shrinker stays at 78,
  and at 61,000 (multiples of 1000 in [0, 10^9]) at 61,000; from
  976,000,000 it stops at 7,625,000. With `find` over 200 seeds, 142
  runs miss 6 (stopping at 18, 30, 42, 78, 90, ...; libhegel reported 1
  in 25) and 198 miss 1000 (164 at 15,625,000). Hypothesis 6.170.29
  stops at the same three values from those starts, and misses 130 of
  200 and 158 of 200. Small.
- **S4. Duplicates earlier, and in subgroups.** *Done 2026-12-06*
  (differences 2.8). Run duplicate shrinking
  second, and when a group won't move together, retry it split by
  constraints and with each member left out (`shrinker/mod.rs:676-707`,
  `integers.rs:511-557`). Small.
- **S5. Lower one choice while raising a nearby one** *Done 2026-12-06*
  (differences 2.8). (+1, +2, +4,
  2^k-1, 2^k, maximum), for any kind with an index
  (`shrinker/index_passes.rs:49-183`): threshold couplings like
  `a * k >= 1000`. Small to medium.
- **S6. Random mutation to escape local minima** *Done 2026-12-06*
  (differences 2.8), for test cases of at
  most 32 choices, given its own stall rules: last pass, 6 failures,
  gives up its turn after an improvement (`shrinker/mutation.rs:46-197`,
  `scheduling.rs:101-203`). Listed as a candidate for the Die Hard case
  in differences 2.1, but it doesn't help there. Medium.
- **S7. Smaller ones** (small each): keep a pair's product while moving
  it (`shrinker/floats.rs:378-531`); after a size choice shrinks, delete
  exactly the lost choices at every later position (`deletion.rs:96-147`);
  move characters between nearby strings or bytes (`strings.rs:281-372`,
  `bytes.rs:134-232`); delete from one repeat of an n-gram to the next
  (`deletion.rs:364-413`); try the simplest non-zero float in a range
  that excludes zero (`floats.rs:53-98`).

### R. Run loop, database, settings (from Hegel)

- **R1. A settable choice limit.** *Done 2026-12-06* as
  `Settings.max_test_case_size` (differences 2.5). proptest overran at 8 KiB of choices
  (`internal/data.mojo:75`), about 900 floats, with no way to change it;
  NuMojo arrays and program generators hit it. libhegel's limit is 2^20
  choices, removable (`native/core/mod.rs:22-25`, `settings.rs:396-425`).
  Small.
- **R2. A two-level result cache**: digests of every result during
  generation, full results in a bounded first-in-first-out store only
  while shrinking (`native/exec_cache.rs`). Less memory for big test
  cases, and clearing the cache no longer drops the shrinker's working
  set. Small.
- **R3. Database hygiene**: delete unreadable entries, write through a
  temporary file and rename (`native/database.rs:95-118`); proptest skips
  bad entries forever and writes in place (`database.mojo:226-236`),
  which matters with `workers` and `fork`. Small.
- **R4. A settings file with named profiles** (`hegel.toml`, found in
  the current directory or above; `config.rs`, `profiles.rs`). It gets
  round Mojo's lack of globals, the reason differences 3.10 gives for
  having none. Medium.
- **R5. Say where a `reproduce=` replay diverged** (`test_runner.rs:252-345`).
  Small.
- **R6. A secondary corpus** (`test_runner.rs:405-440`, `981-1026`).
  proptest leaves it out deliberately (differences 2.5); revisit only
  with a new reason.

### M. Stateful testing (from Hegel)

- **M1. Bundle references by id, not position.** *Done 2026-12-07*
  (differences 1.2). libhegel records the
  id of the variable chosen; a missing id on replay becomes the largest
  one below it (`core/state.rs:3072-3168`). With positions
  (`stateful.mojo:232-276`), deleting an earlier step changes what every
  later reference means, so many shrinks fail. Small to medium.
  Measured on a machine that needs two distinct values above 50 (40
  seeds): 35 shrank to the minimal 3 steps by position (worst 13), 40
  by id. Recording the drawn rather than the repaired id got 39 (the
  shrinker lowered every id choice to 0, so ids followed position).
- **M2. An `assume` in a rule rejects the step, not the test case**
  *Done 2026-12-07* (differences 1.2; also `TypedStateMachine`)
  (`core/state_machine.rs:441-470`, `595-620`), with a cap on rounds.
  proptest lets it reject the test case (`stateful.mojo:417`). Small.
- **M3. Sampled invariants**: an invariant not marked `always_check`
  runs with probability `max(0.01, 1/steps)` per step, a recorded
  boolean (`core/state_machine.rs:623-660`). Small.

### N. Nondeterministic tests (from Hegel)

libhegel handles tests whose outcome varies on replay, aiming at
failures that recur at least 10% of the time
(`libhegel/docs/nondeterminism.md`). In order:

- **N1. Check a new failure before shrinking it**: replay it 4 times,
  stopping at the first miss, and report "failed k of n" at once rather
  than after a wasted shrink (`test_runner.rs:102`, `2846-2910`). Small;
  after H1.
- **N2. Timeouts get the deadline treatment**: 1.25 × `timeout` while
  generating and shrinking, exactly `timeout` on the final replay, and a
  timing-specific message (`internal/engine.mojo:384`, `core.mojo:271`).
  Not from Hegel, but found while comparing. Small.
- **N3. Replay budgets and a strictness setting**: up to 29 replays (the
  budget for a 10% failure rate at 95%) for database reuse, the final
  replay and `reproduce=`; a `warn`/`error` setting; caveats quoting the
  evidence (`nd/mod.rs:406-432`, `settings.rs:280-289`,
  `counterexample.rs:585-650`). Small to medium.
- **N4. Shrinking flaky failures**: accept a shrink only when replays
  show it still fails often enough (Wilson bounds; `nd/mod.rs:84-290`),
  using the existing shrinker. Expensive with `fork`. Medium.
- **N5. The full model** (graph replay, graph shrinker, new database
  format). Large; only worth it with concurrent tests.

### Not porting

- **libhegel as a dependency** (a Mojo frontend to its C ABI): it would
  replace proptest's engine and lose fork mode, the fuzz loop and the
  Pareto front, for a beta ABI that breaks often.
- **Thread clones, workers, concurrent state machines**: Mojo has no
  public thread type or thread-safety checking, and proptest uses
  processes.
- **The Antithesis backend** (`URANDOM`, `libvoidstar`): needs the
  provider trait differences 3.2 defers, and only helps under
  Antithesis.
- **Replacing the DataTree with libhegel's flat cache**: loses novel
  prefixes and exhaustion detection.
- **Big integers, compressed blobs, FNV labels, the output callback,
  temporal types**: no Mojo type, no zlib, already deterministic, not
  needed, out of scope.
