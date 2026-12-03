@fieldwise_init
struct S(Copyable):
    var f0: Int
    var f1: List[Int]


def main():
    var s = S(1, List[Int]([4, 5]))
    for y in s.f1:
        s = S(2, List[Int]([6]))
        print(y)
