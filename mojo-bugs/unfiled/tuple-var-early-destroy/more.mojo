struct R(Copyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del", self.v)


@fieldwise_init
struct S(Movable):
    var f0: R

    def f0_ref(ref self) -> ref[self.f0] R:
        return self.f0


def run(a: Int):
    if case (var b1, var b2) = (S(R(a)), 0):
        print(b1.f0_ref().v)
    if case (var c1, var c2) = (S(R(a + 1)), 0):
        ref r = c1.f0
        print(r.v)
    var t = (List[R]([R(a + 2)]), 0)
    if case (var d1, var d2) = t^:
        print(d1[0].v)
    if case (var e1, var e2) = (Optional[R](R(a + 3)), 0):
        print(e1.value().v)
    if case (var f1, var f2) = (List[R]([R(a + 4)]), 0):
        for x in f1:
            print(x.v)


def main():
    run(7)
