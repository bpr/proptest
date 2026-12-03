def main():
    var l = List[Int]([1, 2, 3])
    for x in l:
        l.append(1)  # (reallocates the buffer x points into)
        print(x)  # expected: an error at this use
    var m = List[Int]([4, 5])
    for y in m:
        m = List[Int]([6])  # (frees the buffer y points into)
        print(y)  # expected: an error at this use
