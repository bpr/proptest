# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""A hint when a test case crashes the process (outside fork mode). Not
in Hypothesis.

A test case that crashes (a segfault, an abort) kills the run before
proptest can report anything: there is no example and nothing saved to
the database. `Settings(fork=True)` finds and shrinks such crashes, but
the user has to know to turn it on. So while a test case runs in-process,
a handler for the fatal signals writes which test crashed and how to
rerun it in fork mode. It then puts back the handlers it replaced (the
Mojo runtime's, which prints a stack trace) and raises the signal again,
so the crash goes on as it would have without proptest.

A signal handler can't take an argument, and Mojo has no globals, so the
message and the replaced handlers live in a process-wide global from the
runtime (the stdlib's private `_Global`). The handler only reads it and
makes async-signal-safe calls (`write`, `sigaction`, `raise`).
"""

from std.ffi import external_call, _Global
from std.memory import Pointer
from std.sys.info import CompilationTarget

comptime _SIGBUS = 10 if CompilationTarget.is_macos() else 7
comptime _SIGNALS = [4, 5, 6, 8, _SIGBUS, 11]
"""The fatal signals the handler catches (those `prepare_child` resets)."""
comptime _N_SIGNALS = 6
comptime _ACTION_WORDS = 19
"""Words in a `struct sigaction`: 152 bytes on Linux, 16 on macOS."""
comptime _FLAGS_AT = 12 if CompilationTarget.is_macos() else 136
"""The byte offset of `sa_flags` in a `struct sigaction`."""
comptime _SA_ONSTACK: Int32 = 1 if CompilationTarget.is_macos() else 0x08000000
"""Run the handler on the alternate signal stack, if one is set (the Mojo
runtime sets one), so that a stack overflow can be reported."""


struct _CrashHint(Movable):
    """The handler's state, in a process-wide global."""

    var message: List[UInt8]
    """The message up to the signal's name."""
    var message_end: List[UInt8]
    """The message after the signal's name."""
    var running: Int
    """1 while a test case runs in this process, 0 otherwise."""
    var installed: Bool
    var old: Array[UInt64, _N_SIGNALS * _ACTION_WORDS]
    """The handlers replaced, a `struct sigaction` for each of `_SIGNALS`."""

    def __init__(out self):
        self.message = List[UInt8]()
        self.message_end = List[UInt8]()
        self.running = 0
        self.installed = False
        self.old = Array[UInt64, _N_SIGNALS * _ACTION_WORDS](fill=0)


def _new_crash_hint() -> _CrashHint:
    return _CrashHint()


comptime _Hint = _Global["proptest_crash_hint", _new_crash_hint]


def _signal_name(sig: Int32) -> StaticString:
    """`signal_name` for the signals in `_SIGNALS`, without allocating."""
    if sig == 4:
        return "SIGILL"
    if sig == 5:
        return "SIGTRAP"
    if sig == 6:
        return "SIGABRT"
    if sig == 8:
        return "SIGFPE"
    if sig == Int32(_SIGBUS):
        return "SIGBUS"
    if sig == 11:
        return "SIGSEGV"
    return "a fatal signal"


def _write(bytes: Span[UInt8, _]):
    """Write `bytes` to stderr (declared as the stdlib declares `write`)."""
    _ = external_call["write", Int](Int32(2), bytes.unsafe_ptr(), len(bytes))


def _on_crash(sig: Int32):
    """The handler: write the hint, restore the replaced handlers, and
    raise `sig` again (it is delivered to them once this returns)."""
    var hint: _Hint.ResultType
    try:
        hint = _Hint.get_or_create_ptr()
    except:
        return
    if hint[].running != 0 and len(hint[].message) > 0:
        _write(hint[].message)
        _write(_signal_name(sig).as_bytes())
        _write(hint[].message_end)
    var old = Int(Pointer(to=hint[].old))
    comptime for i in range(_N_SIGNALS):
        comptime s = _SIGNALS[i]
        _ = external_call["sigaction", Int32](
            Int32(s), old + i * _ACTION_WORDS * 8, Int(0)
        )
    _ = external_call["raise", Int32](sig)


def crash_hint(name: String, seed: UInt64) -> Int:
    """Set up the hint for the test `name`, run with `seed`, installing the
    handler on first use. Returns the address of the flag to set to 1
    while a test case runs in this process (0 if there is no handler)."""
    var hint: _Hint.ResultType
    try:
        hint = _Hint.get_or_create_ptr()
    except:
        return 0
    hint[].message = List[UInt8](
        String("\nproptest: the test at ", name, " crashed (").as_bytes()
    )
    hint[].message_end = List[UInt8](
        String(
            ") while running a test case. To find and shrink the crash,",
            " run it again in fork mode, with the same seed:\n\n",
            "    PROPTEST_FORK=1 PROPTEST_SEED=",
            seed,
            "\n\n",
        ).as_bytes()
    )
    if not hint[].installed:
        hint[].installed = True
        var action = Array[UInt64, _ACTION_WORDS](fill=0)
        Pointer(to=action).unsafe_bitcast[
            def(Int32) thin -> None
        ]()[] = _on_crash
        Pointer[Int32, MutUntrackedOrigin](
            unsafe_from_address=Int(Pointer(to=action)) + _FLAGS_AT
        )[] = _SA_ONSTACK
        var old = Int(Pointer(to=hint[].old))
        comptime for i in range(_N_SIGNALS):
            comptime s = _SIGNALS[i]
            _ = external_call["sigaction", Int32](
                Int32(s),
                Int(Pointer(to=action)),
                old + i * _ACTION_WORDS * 8,
            )
    return Int(Pointer(to=hint[].running))
