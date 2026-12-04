@fieldwise_init
struct S(Copyable):
    var f: List[Int]

    def f_ref(ref self) -> ref[self.f] List[Int]:
        return self.f


def g(p: S) -> Int:
    if case (var a, var b) = (p.copy(), p.f.copy()):
        # a is destroyed after `a.f_ref()`, its last direct use; the
        # assignment then destroys a.f's old list again
        a.f_ref() = List[Int]()
    return 0


def main():
    var s = S(List[Int]([1, 2, 3]))
    for _ in range(3):
        _ = g(s)
    var l = List[Int](capacity=8)
    l.append(5)
    print("done", len(s.f), l[0])
