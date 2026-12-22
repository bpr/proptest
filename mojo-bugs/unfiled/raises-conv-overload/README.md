# A value's call of overloads differing in one parameter's convention is ambiguous when the `var` one raises

**What goes wrong:** two overloads take the same types and differ in one
parameter's convention, read (`p1: Res`) and `var` (`var p1: Res`). When
both raise `X1` but return different types, a call with a value
(`g(Res(2))`) is rejected:

```text
repro.mojo:25:11: error: ambiguous call to 'g'
```

**Expected:** it compiles and prints `2`. A value goes to the `var`
overload, as it does without `raises` (the same two overloads with
different return types, `-> Res` and `-> Int`, print 2), or when both
raise `X1` and return the same type. A place (`var r = Res(3)`, `g(r)`)
goes to the read overload either way.

These are rejected the same way:
- Only the `var` overload raises (`def g(p1: Res) -> Int` and `def g(var
  p1: Res) raises -> Int`, plain `raises` or `raises X1`).

These compile:
- Only the read one raises (the value picks the `var` one).

So the tie-break that sends a value to the `var` overload seems to be
lost whenever the `var` overload raises and the two differ in anything
else (raising or not, or the return type).

**Command:** `pixi run mojo run mojo-bugs/unfiled/raises-conv-overload/repro.mojo`

**Versions:** reproduces on 1.3.0.dev2026113005 and 1.3.0.dev2026111905
(not a regression).

**Found by:** decl_fuzz, validation round 21 (stage 2, seed 14220),
2026-12-02, as BUILD_FAIL: `def g2(var p0: Int, p1: Res) raises X1 ->
Res` and `def g2(var p0: Int, var p1: Res) raises X1 -> Optional[Int]`,
called as `g2(p0=(-1000003), p1=Res(2)).or_else(...)`. The generator's
convention-only overloads (`conv_tie`) already raised as the original
does, but drew their own return type.

**Workaround:** a raising convention-only overload returns the
original's type (`DECL_FUZZ_NO_RAISES_OVERLOAD_WORKAROUND=1` lifts it).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): still ambiguous on all three.
