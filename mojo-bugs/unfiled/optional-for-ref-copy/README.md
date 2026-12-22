# `for ref y in o` over an Optional writes to a copy

**What goes wrong:** `for ref y in o`, with `o` an `Optional[S]` variable,
compiles and binds `y` mutably, but `y.a = 9` doesn't change `o`: the
program prints `5 9`. The same loop over a `List` writes through.

```mojo
var o = Optional[S](S(5))
for ref y in o:
    y.a = 9
print(o.value().a)  # 5
```

**Expected:** either the write goes through to `o`'s payload, as for a
`List` (`9 9`), or `for ref` over an Optional is rejected. The
borrowing `Optional.__iter__(ref self)` returns an iterator over
`self.copy()` (`_OptionalIter`, whose `__next__` returns an owned
element), so `ref y` binds a temporary and the write is silently
dropped. The docstring ("Iterate over the Optional's possibly contained
value") and the iterator's `origin_of(self)` parameter suggest a
reference. A consequence is that the loop body may assign or move `o`
(`o = None`, `own(o^)`) while it iterates, which is fine for a copy but
would not be for a reference. `for x in o` and `for var x in o` behave
as documented, and an Optional of a type that is only Movable can only
be iterated by value (`for x in o^`; the borrowing form is "constraint
failed: Cannot iterate over a non-copyable or non-movable Optional").

This may be a deliberate limitation rather than a compiler bug, but
nothing warns about the lost write.

**Command:** `pixi run mojo run mojo-bugs/unfiled/optional-for-ref-copy/repro.mojo`

**Versions:** the same on 1.3.0.dev2026113005, 1.3.0.dev2026111905,
1.3.0.dev2026111316 and 1.3.0.dev2026110305.

**Found by:** probing `for x in o` for decl_fuzz, 2026-12-01. The
generator doesn't write `for ref` over an Optional; its `for x in o`
loops rely on the copy (the loop variable is a snapshot).

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): unchanged on all three (prints `5 9`).
