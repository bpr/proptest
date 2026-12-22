# `for x in l` doesn't invalidate x when the body appends to or reassigns l

**What goes wrong:** the loop variable of `for x in l:` is a reference
into l's buffer, but an `l.append(e)` or `l = List[Int](...)` in the
body doesn't invalidate it. The next use of x compiles and reads freed
memory:

```text
0 2 3 0 5
```

(expected `1 2 3 4 5` if it ran at all). The loop's iterator keeps the
old buffer's pointer and length too, so the remaining iterations read
freed memory as well. Passing l `mut` to a function that appends
(`g(l)`, then `print(x)`) is the same.

**Expected:** "use of invalidated interior reference 'l["element"]'" at
the use of x, as for a name a list pattern binds (`match l: case [x,
*_]: l.append(1); print(x)` is rejected that way; `pattern.mojo`).

**Related:** for a list field, `for y in s.f1: s = S(...); print(y)` is
rejected, with an odd message: "field 's.f1._storage._alloc' destroyed
out of the middle of a value, preventing the overall value from being
destroyed" (`field.mojo`). Without the later use of y, it compiles, and
the next iteration reads the freed buffer.

**Command:** `pixi run mojo run mojo-bugs/unfiled/list-for-invalidation/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005, 1.3.0.dev2026111905
and 1.3.0.dev2026111316 (not a regression).

**Found by:** probing before adding `for x in l` to decl_fuzz,
2026-12-02.

**Workaround:** decl_fuzz's loop bodies never append to, reassign, move
or pass `mut` the list they iterate (or the variable whose field it
is): FM freezes it for the loop (element writes `l[k] = e` stay
allowed, and show through x).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): both release candidates still compile
repro.mojo and field.mojo, which read freed memory; the nightly rejects
both with "use of invalidated interior reference" (fixed there).
