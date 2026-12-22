# A negative list index crashes the compiler in a large program

**What goes wrong:** `ctx.eref_names[-1]` (a `List[String]` field of a
`mut` struct argument, in a method of a large struct) makes `mojo build`
segfault ("Please submit a bug report", a stack trace through
`mojo+0x7cf2c2`, no source location) instead of reporting an error.

**Expected:** an error. In a small program the same form
(`small.mojo`: `c.names[-1]`, c a `mut` argument) is "function
instantiation failed" ("failed to run the pass manager"): Mojo 1.3's
`List` takes no negative index, and a negative literal fails at compile
time.

**Command:** not reduced. It happened building
`examples/decl_fuzz/decl_fuzz.mojo` (about 20,600 lines) on top of
commit d757081 with the "`ref rN = l[k]`" step's changes, where
`eref_stmt` had

```mojo
var r = self.add(E_INDEX, k, et, [le], [], ctx.eref_names[-1])
```

(`ctx: Ctx`, `mut`; `eref_names: List[String]`). Replacing the index by
`len(ctx.eref_names) - 1` fixed the build. Reducing it would take many
one-minute builds of the generator.

**Versions:** 1.3.0.dev2026113005.

**Found by:** a mistake in decl_fuzz's own source, 2026-12-02 (not a
fuzzer finding).

**Workaround:** none needed: the source shouldn't use a negative index.

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): small.mojo is still "function
instantiation failed" on all three. decl_fuzz.mojo with its three
`ctx.eref_names[len(ctx.eref_names) - 1]` put back as `[-1]` reports
"function instantiation failed" on 1.3.0rc1 instead of crashing (the
build was stopped before its full output was seen; rc4 not tried). Not
retested on the nightly, which rejects decl_fuzz.mojo for other reasons
("use of invalidated interior reference" at `self.stmts[last].e =
self.mark(...)` and two like it).
