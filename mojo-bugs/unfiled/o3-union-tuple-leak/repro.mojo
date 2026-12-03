# Counts live Res values in a page at a fixed address (as decl_fuzz's
# harness does), so that the count survives the optimizer.
from std.ffi import external_call

comptime _LEDGER = 0x180000000000


def _live() -> Pointer[Int, MutUntrackedOrigin]:
    return Pointer[Int, MutUntrackedOrigin](unsafe_from_address=_LEDGER)


def _ledger_init():
    var at = external_call["mmap", Int](_LEDGER, 4096, 3, 0x100022, -1, 0)
    if at != _LEDGER:
        external_call["exit", NoneType](75)


struct Res(Movable):
    var val: Int

    def __init__(out self, val: Int):
        self.val = val
        _live()[] += 1

    def __deinit__(deinit self):
        _live()[] -= 1


@fieldwise_init
struct X1(Copyable, Writable):
    var code: Int


@fieldwise_init
struct S0(Movable):
    var f0: Int
    var f2: Res


__union U0(ImplicitlyCopyable):
    case k0()
    case k1()


@fieldwise_init
struct S1(ImplicitlyCopyable):
    var f0: Int
    var f1: U0
    var f2: U0

    def __init__(out self, p0: S0) raises X1:
        var t = S0(p0.f0, Res(5)).f0
        self = S1(t, U0.k1(), U0.k1())


__union U1:
    case k1(Optional[S0])


def m0(a: Int):
    try:
        var (b0, b1) = (
            (
                U1.k1(Optional[S0](S0(7, Res(7)))) if a > 0 else U1.k1(
                    Optional[S0](None)
                )
            ),
            S1(S0(a, Res(1))),
        )
    except:
        pass


def main():
    _ledger_init()
    m0(16)
    print("live Res values:", _live()[])  # expected: 0
