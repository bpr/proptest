# A value is never destroyed at -O3: a union ternary destructured beside a raising constructor

**What goes wrong:** `var (b0, b1) = (<a ternary of two union values>,
S1(<temporary>))` in a `try`, where `S1`'s constructor raises and makes
a temporary holding a `Res` in its body, leaves one `Res` undestroyed
at -O3 (and at the default level). The program counts live `Res` values
in a page at a fixed address:

```text
$ mojo build -O0 repro.mojo && ./repro
live Res values: 0
$ mojo build -O3 repro.mojo && ./repro
live Res values: 1
```

**Expected:** 0 at every level, as at -O0: every `Res` made (one in the
union's payload, one in `S1`'s argument, one in the constructor's
temporary) is destroyed.

**What it needs:** all of it, it seems. The first element must be a
ternary of union values (`U1.k1(...) if a > 0 else U1.k1(...)`; one
union value, or a ternary of Optionals or structs, doesn't leak); `S1`
must have two fields of the payload-less union `U0` besides its Int
(with one, it doesn't leak); its constructor must make the temporary
`S0(p0.f0, Res(5))` (with `self = S1(p0.f0, ...)` alone it doesn't).
`Optional[S0](None).or_else(S0(...))` for the argument, the `try`'s
nested `try`, methods for functions and other fields don't matter.
Which `Res` is left wasn't determined.

**Command:** `mojo build -O3 mojo-bugs/unfiled/o3-union-tuple-leak/repro.mojo -o /tmp/repro && /tmp/repro`

**Versions:** reproduces on 1.3.0.dev2026113005. Older nightlies
(1.3.0.dev2026111905, 1.3.0.dev2026111316) have no `__union`.

**Found by:** decl_fuzz, validation round 31 (seed 14321, the
`ref rN = l[k]` step, though the program has nothing of it), 2026-12-02,
as UNBALANCED at -O3 in 5 reports of 2 programs; one reduced with a
differential line reducer (UNBALANCED at -O3, not at -O0) and by hand
(the other wasn't kept, so it may be another bug).

**Workaround:** none in the generator yet (rare: 2 programs in 2,000).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): both release candidates still leak one
Res at -O3 and the default level; fixed on the nightly (0 at every
level).
