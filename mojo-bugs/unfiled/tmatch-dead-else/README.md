# A `comptime match` on a type in an `else` a `where` makes dead fails to build

**What goes wrong:** in `def f[n: Int, T: Tr0](p: T) -> Int where n <
2`, the `else` of `comptime if n <= 1:` is dead (the `where` says
`n < 2`). A `comptime match T:` (`case == Int:`) in it is rejected:

```text
repro.mojo:21:24: error: 'Tr0' value has no attribute '_enum_case_names'
```

**Expected:** it compiles and prints `2 0`: the branch is dead, and the
same `comptime match T:` is fine in a live branch, in the dead `else` of
a literal condition (`comptime if 1 < 0:`, function `g`), and without
the `where`. A `comptime match n + 1:` on the value parameter in the
same dead `else` compiles. Mojo seems to check the dead branch assuming
the negation of what the `where` says (as in the comment on
[#7770](https://github.com/modular/modular/issues/7770)), and there it
takes T for a value of its bound and the match for one on an enum's
cases. Every `comptime match T:` in such a branch fails, so the error
points at the first.

**Command:** `pixi run mojo run mojo-bugs/unfiled/tmatch-dead-else/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005 and 1.3.0.dev2026111905
(not a recent regression).

**Found by:** decl_fuzz, stage 2 round (seed 14185), 2026-12-01, as
BUILD_FAIL (one program): `comptime match T:` in the `else` of `comptime
if 1 + n <= 2:` in a function `where (1 + 2) > n and (7 - 4) > n + 1`.
Reduced with the line reducer, then by hand.

**Workaround:** the generator draws no `comptime match` on a type in the
`else` of a `comptime if` on a proposition the body knows
(`Program.in_dead_else`; `DECL_FUZZ_NO_DEAD_TMATCH_WORKAROUND=1` lifts it).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still rejected on all three.
