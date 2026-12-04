def g(p: Span[mut=True, Int, _]) -> List[Int]:
    if len(p) > 0:
        p[0] = 9
    return List[Int]([len(p)])


def main():
    var a = List[Int]([1, 2, 3])
    a = g(a)  # accepted
    var b = List[Int]([1, 2, 3])
    b = g(Span(b))  # accepted
    var c = List[Int]([1, 2, 3])
    c = g(c[0:])  # rejected: "aliasing values passed mutably to 'p'
    #               argument and constructed as a result in 'g' call"
    print(a[0], b[0], c[0])
