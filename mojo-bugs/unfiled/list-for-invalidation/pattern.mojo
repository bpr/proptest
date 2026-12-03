def main():
    var l = List[Int]([1, 2, 3])
    match l:
        case [x, *_]:
            l.append(1)
            print(x)  # rejected, as expected
        case _:
            pass
