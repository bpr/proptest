# Assigning `o.value().copy()` through a `.Some(ref b)` name into o is rejected

**What goes wrong:** in a case `.Some(ref b)` of a `match` on an Optional
variable `o`, `b = o.value().copy()` (a payload that isn't
ImplicitlyCopyable) is rejected:

```text
repro.mojo:18:31: error: aliasing values passed immutably to 'self' argument and constructed as a result in 'copy' call
```

**Expected:** it compiles and prints `1 1`, as it did on
1.3.0.dev2026110305. Copying the payload onto itself is accepted every
other way (`g` in the repro): through `ref v = o.value()`, as `b =
b.copy()`, in a ternary, or as `o.value() = o.value().copy()`; and so is
`b = o.value()` for an ImplicitlyCopyable payload, or a struct pattern's
`ref x` assigned `t.s.copy()`. Only the `.Some(ref b)` name with a
direct `.copy()` of `o.value()` fails, so the copy seems to be
constructed in place into `b`'s storage while `o.value()` still borrows
it.

**Command:** `pixi run mojo run mojo-bugs/unfiled/some-ref-copy/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005, 1.3.0.dev2026111905 and
1.3.0.dev2026111316; compiles on 1.3.0.dev2026110305 (a regression
between those two).

**Found by:** decl_fuzz, near-miss round
`DECL_FUZZ_NEAR=opt_none,ref_payload,opt_implicit`, seed 14003,
2026-11-30, as BUILD_FAIL (4 distinct programs), in the step that added
`o.value()` where a `.Some` case knows the value is there.

**Workaround:** the generator doesn't write `o.value().copy()` while a
`.Some(ref bN)` name into o is in scope
(`DECL_FUZZ_NO_SOME_REF_COPY_WORKAROUND=1` lifts it).
