# `b = o.value().copy()` through a `.Some(ref b)` name into o is rejected
# since 1.3.0.dev2026111316 (accepted, printing 1, on 1.3.0.dev2026110305).


struct S(Copyable):
    var f0: Int

    def __init__(out self, f0: Int):
        self.f0 = f0


def f() -> Int:
    var o = Optional[S](S(1))
    match o:
        case .Some(ref b):
            # error: aliasing values passed immutably to 'self' argument
            # and constructed as a result in 'copy' call
            b = o.value().copy()
        case _:
            pass
    return o.value().f0


def g() -> Int:
    # The same copy of a place onto itself, accepted every other way.
    var o = Optional[S](S(1))
    ref v = o.value()
    v = o.value().copy()  # a `ref` to the payload
    match o:
        case .Some(ref b):
            b = b.copy()  # the name's own copy
            b = (o.value().copy() if o else S(2))  # in a ternary
        case _:
            pass
    o.value() = o.value().copy()  # the accessor itself
    return o.value().f0


def main():
    print(f(), g())
