# A slice passed for a mutable Span is "aliasing" the assignment's target; the whole list isn't

**What goes wrong:** `x = g(x[0:])`, with `g(p: Span[mut=True, Int, _])`
returning a `List[Int]`, is rejected:

```text
repro.mojo:13:10: error: aliasing values passed mutably to 'p' argument and constructed as a result in 'g' call
    c = g(c[0:])
         ^~~~~~~
```

But `x = g(x)` and `x = g(Span(x))`, which pass the same elements
mutably, and through an origin that covers more (x's, not
`x["element"]`), compile and run (`3 3`).

**Expected:** the same answer for all three. Either the argument is dead
before the result is assigned to x (accept all three; that's what Mojo
does for the whole list), or the result is constructed into x while the
span is live (reject all three).

**Command:** `mojo build -o /tmp/repro mojo-bugs/unfiled/slice-result-alias/repro.mojo`

**Versions:** 1.3.0.dev2026113005. 1.3.0.dev2026111905 and
1.3.0.dev2026111316 do the same, but their message says "passed
immutably" (not a regression).

**Found by:** decl_fuzz, round 42b (span_inval mutant run, seed 14493),
2026-12-03: `v0 = g0(r1[0:])`, r1 a `ref` to v0, from the new mutable
slice arguments.

**Workaround:** take_place makes no slice of a place whose root variable
is the target of the statement's assignment (Ctx.assign_root).
