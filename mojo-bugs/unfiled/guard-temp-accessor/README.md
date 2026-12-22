# A `guard case` on a reference into a temporary through an accessor fails to build

**What goes wrong:** `guard case S(f1=b) = g(x).f0_ref() else: ...`,
where `g(x)` returns a temporary `B` and `f0_ref(ref self) ->
ref[self.f0] S` is an accessor, fails to build, at -O0 and at the
default optimization level:

```text
repro.mojo:26:12: error: operand #0 does not dominate this use
repro.mojo:26:12: note: see current operation: "pop.stack_alloc.lifetime.end"(%2) : (!kgen.pointer<struct<(struct<(scalar<index>, scalar<index>) memoryOnly>) memoryOnly>>) -> ()
repro.mojo:24:27: note: operand defined here (op in a child region)
mojo: error: failed to run the pass manager
```

**Expected:** it compiles and prints `4`. The same happens with a
refutable pattern (`S(f0=3, f1=b)`), with a name (`guard case b =
g(x).f0_ref().f1`), and in a later clause (`guard x > 0; case ...`).
It compiles when the subject is a value made from the reference
(`g(x).f0_ref().copy()`, `g(x).f0_ref().f1 + 1`, a tuple, a
constructor's argument, a ternary), when it's a plain field of the
temporary (`g(x).f0`), and as `if case` instead of `guard`. The note
suggests that the temporary's stack slot ends its lifetime inside the
`guard`'s region while the bindings, which stay in scope after the
`guard`, still use it. This looks like the same family as
[#7690](https://github.com/modular/modular/issues/7690) (a `guard`'s
later clause on a field of a temporary, at -O0), but it's a first clause,
at every optimization level, and needs the accessor.

**Command:** `pixi run mojo run mojo-bugs/unfiled/guard-temp-accessor/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005. The cached older
nightlies (1.3.0.dev2026111905 and before) don't have `guard`, so
whether it's a regression is unknown.

**Found by:** decl_fuzz, near-miss round
`DECL_FUZZ_NEAR=loop_exit,kwarg,deferred,pat_ref` (seed 14085),
2026-12-01, as BUILD_FAIL (one program, three times): `guard case S3(f1=b2)
as b3 = g1(v0, v1^).f0_ref() else:` in a stage 2 part of the program.
Reduced with the line reducer, then by hand.

**Workaround:** the generator copies such a subject in a `guard`
(`.copy()`), as it already did for #7690's form
(`DECL_FUZZ_NO_GUARD_FIELD_WORKAROUND=1` lifts both).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still fails to build on all three.
