# `guard case` with a list pattern's `*name` crashes the compiler

**What goes wrong:** a `guard` whose list pattern binds the rest of the
list to a name crashes the parser:

```text
Stack dump:
0.	Program arguments: mojo run repro.mojo
1.	Crash resolving decl body at loc("repro.mojo":1:5)
    >> def f(l: List[Int]) -> Int:
2.	Crash parsing statement at loc("repro.mojo":2:5)
    >>     guard case [_, *m] = l else:
 #4 mlir::TypedAttr::getType() const (libMLIR.so)
```

**Expected:** it compiles and prints `2`. The same with `[*m]`, `[a, *m,
z]` and later clauses. `*_` doesn't crash, and `if case [_, *m] = l:`
and `match` compile.

**Command:** `pixi run mojo run mojo-bugs/unfiled/guard-list-star-crash/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005. The cached older
nightlies (1.3.0.dev2026111905 and before) don't have `guard`.

**Found by:** probing `guard` on lists for decl_fuzz (2026-12-02), as
for guard-list-name.

**Workaround:** in a `guard`, decl_fuzz's list patterns have only `*_`
stars (`DECL_FUZZ_NO_GUARD_LIST_WORKAROUND=1` lifts it).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still crashes the compiler on all three.
