from std.tempfile import TemporaryDirectory


def f() raises:
    with TemporaryDirectory() as d:
        raise Error("raised inside the with block")


def main():
    try:
        f()
        print("BUG: the error was swallowed")
    except e:
        print("ok: the error propagated:", e)
