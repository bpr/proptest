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
