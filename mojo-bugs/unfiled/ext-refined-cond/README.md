# Extension conformance ignored when a conditional conformance refines the trait

**What goes wrong:** struct `B[T]` conforms to `Tr1` only `where
conforms_to(T, Tr2)`, and to `Tr0` (which `Tr1` refines) unconditionally,
through `__extension B(Tr0)`. Calling `Tr0`'s default method `m1` on a
`B[U]` where `U` isn't known to conform to `Tr2` is rejected:

```text
repro.mojo:31:19: error: invalid call to 'm1': lacking evidence to prove correctness
```

(In the generated program it was also "each candidate requires 1 implicit
conversion", and "violated constraint ... conforms_to(T, Tr2)" for a call
inside the struct's own methods.)

**Expected:** the extension makes `B[U]` a `Tr0` for every `U`, so `m1`
resolves (prints `1`). Without the extension, the error is right.

**Command:** `pixi run mojo run mojo-bugs/unfiled/ext-refined-cond/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005 and 1.3.0.dev2026111705.

**Found by:** decl_fuzz, mutant round `DECL_FUZZ_MUTANTS=opt_take,opt_copy`,
seed 13023, 2026-11-30, as WRONG_LINE (rejected on unmarked lines). Related
to the extension-conformance issues #7832 and #7833.

**Workaround:** the generator doesn't declare a trait in an `__extension`
when the struct's conditional conformance's trait refines it
(`DECL_FUZZ_NO_EXT_COND_WORKAROUND=1` lifts it).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still rejected on all three.
