# A literal case repeated with an `as` name makes an Int `match` exhaustive

**What goes wrong:** in `match n:` with `case 7:` and then `case 7 as
b:`, a value that matches no case (here 2) crashes the program instead
of falling through to `return 0`:

```text
repro.mojo:5:16: warning: case is unreachable; '7' is already covered by a previous case
repro.mojo:2:5: warning: 'match' is not exhaustive; add a '_' case
repro.mojo:7:12: warning: unreachable code after match statement that does not fall through
mojo: error: execution crashed
```

The two warnings disagree: the match is "not exhaustive", yet the code
after it is "unreachable". Evaluated at compile time (`comptime k =
f(2)`), it is "failed to fold operation hlcf.unreachable", pointing at
the `as`.

**Expected:** it prints `0`. The second case is dead (Mojo says so);
the match falls through for 2.

**Related:** this is the failure of #7828 (filed: a *negative* literal
in two cases makes the match exhaustive), with a positive literal. #7828
says a positive literal twice works, and it does without `as` (`case
7:` twice prints 0). With an `as` name on either case (`case 7 as c:`
then `case 7:`, or both), or with the first case an or-pattern (`case 7
| 8:` then `case 7 as b:`), it crashes. A `case _:` at the end crashes
the same way. A guard on the second case, tuple subjects (`case (7,
_):` then `case (7 as b, _):`), `.Some(7)` twice with `as`, and a
partly covered `case 7 | 8 as b:` all work.

**Command:** `pixi run mojo run mojo-bugs/unfiled/dup-case-as/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005, 1.3.0.dev2026111905
and 1.3.0.dev2026111316 (not a regression).

**Found by:** decl_fuzz, validation round 22, near-miss run
(`DECL_FUZZ_NEAR=1`, seed 14237), 2026-12-02, as a BUILD_FAIL of the
compile-time twin (`case 9223372036854775807:` then `case
9223372036854775807 as b2 as b3:`; the run-time build printed wrong
values, then stopped). The generator's #7828 workaround,
`fresh_literals`, looked under one `as` name only.

**Workaround:** the same as #7828's: no literal in two cases of an Int
`match` (`fresh_literals`, now under any number of `as` names;
`DECL_FUZZ_NO_DUP_CASE_WORKAROUND=1` lifts it).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still crashes on both release
candidates; fixed on the nightly (prints 0).
