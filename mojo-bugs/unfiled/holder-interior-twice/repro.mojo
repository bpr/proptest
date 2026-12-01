# Reading an Optional's payload twice through a holder of it (a struct
# wrapping a Pointer with a mutable origin), in the arguments of one call,
# is "use of invalidated interior reference 'v1["value"]'".

from std.memory import Pointer


@fieldwise_init
struct H[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](ImplicitlyCopyable):
    var p: Pointer[Self.T, Self.o]


def at[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](h: H[T, o]) -> ref[o] T:
    return h.p[]


def hold[mut: Bool, //, T: AnyType, o: Origin[mut=mut]](ref[o] x: T) -> H[T, o]:
    return H(Pointer(to=x))


def add(x: Int, y: Int) -> Int:
    return x + y


def f(a: Int) -> Int:
    var v1 = Optional[Int](a)
    var h = hold(v1)
    ref r = v1
    var ok = add(v1.value(), v1.value()) + add(r.value(), r.value())
    # error: use of invalidated interior reference 'v1["value"]'
    return ok + add(at(h).value(), at(h).value())


def main():
    print(f(3))
