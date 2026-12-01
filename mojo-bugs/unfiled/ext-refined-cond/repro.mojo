trait Tr0(ImplicitlyCopyable, Deinitable):
    def m1(self) -> Int:
        return 1


trait Tr1(Tr0):
    pass


trait Tr2(Tr0):
    pass


@fieldwise_init
struct I(Tr1):
    var x: Int


@fieldwise_init
struct B[T: Tr1](ImplicitlyCopyable, Tr1 where conforms_to(T, Tr2)):
    var f0: Self.T


# B conforms to Tr0 unconditionally, so Tr0's default m1 should be callable
# on any B[T]
__extension B(Tr0):
    pass


def g[U: Tr1](p: U) -> Int:
    return B[U](p).m1()


def main():
    print(g(I(3)))
