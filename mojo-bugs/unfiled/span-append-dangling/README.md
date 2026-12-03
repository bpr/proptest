# A Span of a list survives an append to the list, then reads freed memory

**What goes wrong:** `var s = Span(l)` takes l's origin, not its
buffer's, so `l.append(e)` (which may reallocate) doesn't invalidate s.
The next use of s compiles and reads the freed buffer:

```text
$ mojo build repro.mojo && ./repro
400 4 100
```

The span's four elements read as 100 each: the freed buffer, reused by
`other`. The right total is 10. The same happens at -O3.

**Expected:** "use of invalidated interior reference" at the use of s, as
for `ref r = l[0]` after `l.append(e)`, or a name a list pattern binds
into l.

**Related:** list-for-invalidation, where a `for x in l:` loop's variable
and iterator survive an append in the body. The stdlib knows this one:
Span's constructor from a List says "TODO: This should carry the List's
interior origin and should not need a rebind"
(`std/collections/span.mojo`). A mutable Span passed to a function
(`def g(s: Span[mut=True, Int, _])`, `g(l)`) does invalidate the names a
list pattern bound into l, and so does reading a mutable span variable:
it acts like a holder with a mutable origin.

**Command:** `mojo build -o /tmp/repro mojo-bugs/unfiled/span-append-dangling/repro.mojo && /tmp/repro`

**Versions:** reproduces on 1.3.0.dev2026113005, 1.3.0.dev2026111905
and 1.3.0.dev2026111316 (not a regression).

**Found by:** probing for decl_fuzz's "Span beyond `*name`" step,
2026-12-03, before generating Span variables.

**Workaround:** decl_fuzz binds no `var s = Span(l)` locals. It has only
Span parameters, whose arguments live for the call, and `*name` views,
whose list is frozen while they're in scope. So nothing appends to a
list while a span of it is live.
