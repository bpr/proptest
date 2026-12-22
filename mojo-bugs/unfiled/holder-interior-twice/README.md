# Two reads of an Optional's payload through a holder in one call are "use of invalidated interior reference"

**What goes wrong:** `h` holds a mutable pointer to an `Optional[Int]`
variable `v1` (a struct wrapping `Pointer[T, o]`, read with `at(h) ->
ref[o] T`). Passing `at(h).value()` twice as arguments of one call is
rejected:

```text
repro.mojo:33:32: error: use of invalidated interior reference 'v1["value"]'
```

The same holds for any two such reads in one call's arguments, also
nested (`f(at(h).value(), U0.k0(at(h).value(), 1))`, a struct
constructor), and for a `Variant` read twice through a holder,
`f(at(h)[Int], at(h)[Int])`.

**Expected:** it compiles and prints `18`, as it does on
1.3.0.dev2026111905. Nothing is written: the same two reads through the
variable itself (`v1.value()`), through `ref r = v1`, or of a `List`'s
element through the holder (`at(h)[0]`) all compile. The second read
seems to be taken for a mutable access to v1 (`at` returns a reference
with a mutable origin), which invalidates the first read's reference
before the call.

**Maybe intended:** a related form fails on 1.3.0.dev2026111905 as
well: a payload read directly, then a call given a holder of the
variable around it, `add(s.f1.value(), at(h).f0)` or `s.f1.value() +
at(h).f0` (s a struct with an `Optional[Int]` field f1, h a holder of
s), is "use of invalidated interior reference 's.f1["value"]'", pointing
at the `at(h)` call. That one looks deliberate: `at` is given a pointer
with s's mutable origin, so it could empty s.f1 while the reference into
its payload is live, as a `mut self` accessor could (`s.f1.value() <
s.f4_mut()`, rejected the same way). The holder call first (`add(at(h).f0,
s.f1.value())`), a `ref` binding (`ref r = s`, `r.f0`) and a bare
`Pointer` (`p[].f0`) are fine. By that rule the second `at(h)` in this
repro may invalidate the first one's reference, and 1.3.0.dev2026113005
may have closed a hole rather than opened one; still, `at(h)` only reads
there, and the error points at a reference no write can reach. (Found
2026-12-01 in the "Optional leftovers" step; decl_fuzz now avoids both
forms, Ctx.interior.)

**Command:** `pixi run mojo run mojo-bugs/unfiled/holder-interior-twice/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005; compiles on
1.3.0.dev2026111905, 1.3.0.dev2026111316 and 1.3.0.dev2026110305 (a
regression between 1119 and 1130).

**Found by:** decl_fuzz, near-miss rounds `DECL_FUZZ_NEAR=1` (seed 14025)
and `DECL_FUZZ_NEAR=opt_none,ref_payload,opt_implicit` (seed 14022),
2026-11-30, as BUILD_FAIL (4 distinct programs), in the step that added
Optional fields and `o.value()` on known values, which made such reads
common.

**Workaround:** the generator doesn't spell an Optional or Variant place
through a holder (`DECL_FUZZ_NO_HOLDER_INTERIOR_WORKAROUND=1` lifts it).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still rejected on all three.
