# `TemporaryDirectory` swallows any error raised inside its `with` block

**What goes wrong:** an error raised inside `with TemporaryDirectory() as
d:` is silently dropped. The program goes on after the block as if
nothing were raised:

```text
BUG: the error was swallowed
```

**Expected:** the error propagates after the directory is removed, as
in Python, where `TemporaryDirectory.__exit__` returns `None`:

```text
ok: the error propagated: raised inside the with block
```

**Cause:** in `std/tempfile/tempfile.mojo`, the error form of
`__exit__` removes the directory and returns `True` when that worked:

```mojo
def __exit__(self, err: Error) -> Bool:
    try:
        self.__exit__()
        return True
    except:
        return False
```

In Mojo's context manager protocol, `__exit__(err)` returning `True`
means the error was handled, so it is suppressed. The docstring ("True
if the temporary directory was removed successfully") reads the return
value as a success flag. The fix is to return `False` after cleanup,
so the error always propagates (or to raise `err` again).

**Seen with:** Mojo 1.3.0rc1 (14506857) and 1.4.0.dev2026121205
(01b24369).

**How it was found:** a contract in `tests/test_contracts.mojo` put its
assertions inside the `with` block, and passed with the bug it checks
for put back in. Every failing assertion, and every `assume`, vanished.

**Workaround:** keep code that may raise out of the block: compute the
results inside it, then assert after it.

Run with `mojo run repro.mojo`.

**Retested 2026-12-17** on 1.3.0rc1 (14506857), 1.3.0rc4 (421b1046) and
1.4.0.dev2026121615 (168a6a15): both release candidates still swallow
the error; fixed on the nightly (the error propagates).
