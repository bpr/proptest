# A `guard case` whose subject is a `ref` accessor of a temporary fails to
# build: "operand #0 does not dominate this use".


@fieldwise_init
struct S(ImplicitlyCopyable):
    var f0: Int
    var f1: Int


@fieldwise_init
struct B(Movable):
    var f0: S

    def f0_ref(ref self) -> ref[self.f0] S:
        return self.f0


def g(x: Int) -> B:
    return B(S(x, x + 1))


def f(x: Int) -> Int:
    guard case S(f1=b) = g(x).f0_ref() else:
        return -1
    return b


def main():
    print(f(3))  # expected: 4
