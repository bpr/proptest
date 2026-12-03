# A name a `guard case` binds into a list is "use of invalidated interior reference"

**What goes wrong:** a `guard` whose list pattern binds a name to an
element fails to build, though nothing writes the list:

```text
repro.mojo:2:5: error: use of invalidated interior reference 'l["element"]'
    guard case [a, *_] = l else:
    ^
repro.mojo:2:17: note: origin was defined here, after the reference was formed
    guard case [a, *_] = l else:
                ^
mojo: error: failed to run the pass manager
```

**Expected:** it compiles and prints `4`. The same happens whether or
not the name is used after the `guard` (`return 7`), with `[a]`, `[*_,
a]`, `ref a`, a temporary subject (`= g(x)`, `= l.copy()`), in a later
clause (`guard x > 0; case [a, *_] = l`), and nested in a struct pattern
(`guard case S(f1=[a, *_]) = s`, "'s.f1["element"]'"). It compiles with
`if case [a, *_] = l:` and `match`, with `var a` (a copy), with a
pattern that binds nothing (`[1, *_]`, `[_, *_]`), and with names a
`guard` binds into a struct's fields or an Optional's payload
(`guard case S(f0=x, f1=_) = s; case .Some(y) = o`). The note suggests
the `guard` orders the list's origin after the element reference it
forms.

**Command:** `pixi run mojo run mojo-bugs/unfiled/guard-list-name/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005. The cached older
nightlies (1.3.0.dev2026111905 and before) don't have `guard`.

**Found by:** probing `guard` on lists for decl_fuzz (2026-12-02), in
the step that added List fields, `ref` names in list patterns and
indexing; decl_fuzz then hit it on its own in a stage 2 smoke round
(seed 14205, one BUILD_FAIL in 100 programs) through a List field's
pattern in a struct pattern: `guard case V0[2](f1=b7, f3=[b8]) = (...);
... else:`, "'anonymous*.f3["element"]'".

**Workaround:** in a `guard`, decl_fuzz's list patterns bind no names by
reference: elements are `_`, literals, or `var` names, and stars `*_`
(`DECL_FUZZ_NO_GUARD_LIST_WORKAROUND=1` lifts it, along with
guard-list-star-crash's).
