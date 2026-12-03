# A Span of a list stays usable after the list is appended to (and
# reallocated): its next read is of the freed buffer.


def total(s: Span[Int, _]) -> Int:
    var t = 0
    for x in s:
        t += x
    return t


def main():
    var l = List[Int]([1, 2, 3, 4])
    var s = Span(l)
    for i in range(1000):
        l.append(i)  # (reallocates: the old buffer is freed)
    # (reuse the freed memory)
    var other = List[Int](length=4, fill=100)
    print(total(s), len(s), other[0])
