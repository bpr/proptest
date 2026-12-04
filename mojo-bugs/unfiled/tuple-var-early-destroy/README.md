# A tuple pattern's `var` name is destroyed before a reference into it is read

**What goes wrong:** a name bound with `var` out of a temporary tuple by
a case pattern (`if case (var b1, var b2) = (List[R]([R(a)]), 0):`, or
the same in `match`) is destroyed right after its last direct use, even
when that use returns a reference that's read afterwards: `b1[0].v`
reads the list's buffer after the list is freed. At run time it reads
whatever is there (at -O0 and -O3):

```text
$ mojo run repro.mojo
del 7
del 7
run time: 0
```

(the second `del 7` is the list's element, destroyed before the read;
expected `7`; with `List[Int]`, a garbage number). At compile time the
interpreter catches it:

```text
$ mojo build comptime.mojo
comptime.mojo:7:5: error: function instantiation failed
comptime.mojo:1:5: note: failed to interpret function @comptime::first(...)
comptime.mojo:3:18: note: accessing memory that was freed
```

**Expected:** b1 lives until the reference is read, as for `var b1 =
List[R](...)`, `var (b1, b2) = (...)` (destructuring), or a `ref` name
in the pattern (`(ref b1, var b2) = t`), which all print 7.

**What it needs:** a `var` name of a tuple subject that's a temporary
(also `t^`), whose last use takes a reference into it. `more.mojo`
shows each one destroyed before the read: `b1.f0_ref().v`, `ref r =
c1.f0; r.v`, `e1.value().v` on an Optional, `for x in f1:`. Only the list
ones read a freed heap buffer; the others read stale bytes in place, so
they print the right value. Another use of the name after the
reference's (`print(b1[0].v); print(len(b1))`) keeps it alive. It looks
like #7767's family: the pieces share the tuple's origin, so a
reference into one doesn't extend that piece's lifetime.

**A write is a double free** (`write.mojo`, found in round 43, seed
14521, 2026-12-03): `if case (var a, var b) = (p.copy(), p.f.copy()):`
then `a.f_ref() = List[Int]()`. a is destroyed after the accessor call,
freeing a.f's list, and the assignment destroys that list again. The
program segfaults later, in an unrelated allocation (all three nightlies
below); its compile-time twin is "accessing memory that was freed". With
`a.f = List[Int]()` (by name), or the second element an Int, it runs.

**Command:** `mojo run mojo-bugs/unfiled/tuple-var-early-destroy/repro.mojo`
(and `mojo build -o /tmp/write mojo-bugs/unfiled/tuple-var-early-destroy/write.mojo && /tmp/write`)

**Versions:** reproduces on 1.3.0.dev2026113005, 1.3.0.dev2026111905
and 1.3.0.dev2026111316 (not a regression).

**Found by:** decl_fuzz, validation round 33 (seed 14351, the "indexes
that aren't literals" step, though the reference was a literal `b1[0]`),
2026-12-03, as a BUILD_FAIL of the compile-time twin (6 reports of one
program), reduced with a line reducer and by hand.

**Workaround:** decl_fuzz's `list_places` leaves out variables bound out
of a temporary tuple (`Ctx.from_tuple`), so nothing indexes, iterates
or matches them (DECL_FUZZ_NO_TUPLE_LIST_WORKAROUND=1 lifts it). Structs
and Optionals out of tuples keep their accessors for reads: their early
destruction isn't visible in their values (a Res's count is still
balanced). Writes to them are by name only (`spell`, write).
