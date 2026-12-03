struct C(Copyable):
    var names: List[String]

    def __init__(out self):
        self.names = ["a"]


def f(mut c: C) raises -> String:
    var s = String(c.names[-1])
    return s


def main() raises:
    var c = C()
    print(f(c))
