# Swarm testing a data structure, translated from TigerBeetle's "Swarm
# Testing Data Structures" (matklad, 2025-04-23,
# https://tigerbeetle.com/blog/2025-04-23-swarm-testing-data-structures/).
#
# The test drives an intrusive FIFO queue and a model (a plain ring
# buffer of values) with the same random actions, push, pop and empty,
# and checks that they agree. Choosing each action uniformly keeps the
# queue short: pushes and pops cancel out. Swarm testing instead draws,
# once per run, a random non-empty subset of the actions and random
# weights for them (`random_enum_weights`), then draws every action of the
# run by those weights (`enum_weighted`). Some runs only push, some push
# far more than they pop, some never ask `empty`, and the deep states
# get reached.
#
# The Zig gets its actions by reflection: `std.meta.DeclEnum(Queue)` is an
# enum of the queue's public declarations, `std.enums.EnumFieldStruct`
# makes the struct of a u64 weight per action, and a `switch` over the
# enum without an `else` fails to compile when the queue gains a method
# the test doesn't cover. In Mojo:
# - Reflection sees a struct's fields but not its methods, so the actions
#   are the fields of a weights struct the test declares
#   (`QueueActions`): the struct EnumFieldStruct would make, written out.
#   An action is the index of its field; `reflect[W].field_names()` names
#   it.
# - `enum_uniform`, `enum_weighted` and `random_enum_weights` are generic
#   over any such struct, reading and writing its fields with
#   `reflect[W].field_ref[i]` in a `comptime for`.
# - The switch is a `comptime for` over the fields with a `comptime if`
#   on each name (`run_action`): a field with no property is a
#   compile-time error (`comptime assert False`), as Zig's switch is.
# - Zig's queue reads `T.next` by duck typing; here `QueueType[T]` finds
#   T's `next` field with `reflect[T].field_index["next"]()` and checks
#   its type with `rebind`, both at compile time.
#
# The PRNG is TigerBeetle's (stdx.PRNG: xoshiro256++, with `Ratio`,
# `chance` and `Combination`); `int_inclusive` rejects to stay unbiased
# where TigerBeetle uses Lemire's method.
#
# Running it does two things:
# 1. The swarm test the post ends with, for RUNS runs of N actions each.
#    SWARM_SEED=<n> replays a seed; a failure prints the seed and the
#    run's weights.
# 2. A comparison, with a planted bug: a queue whose count is 8 bits
#    wide, so `empty()` lies once 256 items are queued. Uniform choice
#    hardly ever gets there; swarm testing does, in some runs.
#
#   pixi run mojo run -I . examples/swarm_testing.mojo

from std.memory import Pointer
from std.memory.alloc import unsafe_alloc
from std.os import abort, getenv
from std.reflection import reflect
from std.time import perf_counter_ns

comptime N = 1_000
"""Actions per run."""
comptime RUNS = 100
"""Runs of the swarm test, each with its own weights."""
comptime DEMO_RUNS = 200
"""Runs of each strategy against the planted bug."""


# ---- PRNG (TigerBeetle's stdx.PRNG, on xoshiro256++)


@fieldwise_init
struct Ratio(ImplicitlyCopyable):
    """A probability, numerator / denominator."""

    var numerator: UInt64
    var denominator: UInt64


def ratio(numerator: UInt64, denominator: UInt64) -> Ratio:
    debug_assert(denominator > 0 and numerator <= denominator)
    return Ratio(numerator, denominator)


struct PRNG(Movable):
    var s0: UInt64
    var s1: UInt64
    var s2: UInt64
    var s3: UInt64

    def __init__(out self, seed: UInt64):
        # (the state from splitmix64, as xoshiro's authors advise)
        var x = seed
        self.s0 = _splitmix64(x)
        self.s1 = _splitmix64(x)
        self.s2 = _splitmix64(x)
        self.s3 = _splitmix64(x)

    def next(mut self) -> UInt64:
        var result = _rotl(self.s0 + self.s3, 23) + self.s0
        var t = self.s1 << 17
        self.s2 ^= self.s0
        self.s3 ^= self.s1
        self.s1 ^= self.s2
        self.s0 ^= self.s3
        self.s2 ^= t
        self.s3 = _rotl(self.s3, 45)
        return result

    def int_inclusive(mut self, max: UInt64) -> UInt64:
        """Uniform in [0, max]."""
        if max == UInt64.max:
            return self.next()
        var bound = max + 1
        # (reject the low values that would bias the remainder)
        var threshold = (0 - bound) % bound
        while True:
            var r = self.next()
            if r >= threshold:
                return r % bound

    def range_inclusive(mut self, min: UInt64, max: UInt64) -> UInt64:
        """Uniform in [min, max]."""
        debug_assert(min <= max)
        return min + self.int_inclusive(max - min)

    def index(mut self, length: Int) -> Int:
        """Uniform in [0, length): an index into something that long."""
        debug_assert(length > 0)
        return Int(self.int_inclusive(UInt64(length - 1)))

    def chance(mut self, r: Ratio) -> Bool:
        """True with probability r."""
        return self.int_inclusive(r.denominator - 1) < r.numerator

    def enum_uniform[W: AnyType](mut self) -> Int:
        """An action of W (the index of one of its fields), uniformly."""
        return self.index(reflect[W].field_count())

    def enum_weighted[W: AnyType](mut self, weights: W) -> Int:
        """An action of W, each with probability its field's weight over
        the total of them."""
        comptime n = reflect[W].field_count()
        var total: UInt64 = 0
        comptime for i in range(n):
            total += rebind[UInt64](reflect[W].field_ref[i](weights))
        debug_assert(total > 0)
        var pick = self.int_inclusive(total - 1)
        comptime for i in range(n):
            var weight = rebind[UInt64](reflect[W].field_ref[i](weights))
            if pick < weight:
                return i
            pick -= weight
        abort("enum_weighted: unreachable")


def _splitmix64(mut x: UInt64) -> UInt64:
    x += 0x9E3779B97F4A7C15
    var z = x
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
    return z ^ (z >> 31)


def _rotl(x: UInt64, k: UInt64) -> UInt64:
    return (x << k) | (x >> (64 - k))


struct Combination(Movable):
    """Picks `sample` of `total` items, one decision at a time and without
    allocating: `take` says whether to take the next item."""

    var total: Int
    var sample: Int
    var taken: Int
    var seen: Int

    def __init__(out self, *, total: Int, sample: Int):
        debug_assert(sample <= total)
        self.total = total
        self.sample = sample
        self.taken = 0
        self.seen = 0

    def done(self) -> Bool:
        return self.taken == self.sample and self.seen == self.total

    def take(mut self, mut prng: PRNG) -> Bool:
        debug_assert(self.seen < self.total)
        debug_assert(self.taken <= self.sample)
        # (k still to take of the n left: take this one with probability
        # k / n)
        var n = self.total - self.seen
        var k = self.sample - self.taken
        var result = prng.chance(ratio(UInt64(k), UInt64(n)))
        self.seen += 1
        if result:
            self.taken += 1
        return result


def random_enum_weights[W: Defaultable & Movable](mut prng: PRNG) -> W:
    """Weights for the swarm: a random non-empty subset of W's actions gets
    weights from 1 to 100, the others 0."""
    comptime n = reflect[W].field_count()
    var weights = W()
    var combination = Combination(
        total=n, sample=Int(prng.range_inclusive(1, UInt64(n)))
    )
    comptime for i in range(n):
        var weight: UInt64 = 0
        if combination.take(prng):
            weight = prng.range_inclusive(1, 100)
        rebind[UInt64](reflect[W].field_ref[i](weights)) = weight
    debug_assert(combination.done())
    return weights^


def weights_text[W: AnyType](weights: W) -> String:
    """`push=37 pop=0 empty=12`."""
    comptime names = reflect[W].field_names()
    var out = String()
    comptime for i in range(reflect[W].field_count()):
        if i > 0:
            out += " "
        out += String(
            materialize[names[i]](),
            "=",
            rebind[UInt64](reflect[W].field_ref[i](weights)),
        )
    return out^


# ---- the queue under test, and the model


comptime ItemPtr = Pointer[Item, MutUntrackedOrigin]


struct Item(Movable):
    """An element that carries its own link, as the queue wants."""

    var value: UInt64
    var next: Optional[ItemPtr]

    def __init__(out self, value: UInt64):
        self.value = value
        self.next = None


struct QueueType[T: AnyType, count_type: DType = DType.uint64](Movable):
    """An intrusive FIFO queue: elements of T, linked through their own
    `next: Optional[Pointer[T, MutUntrackedOrigin]]` field (found by
    reflection), pushed at `in_` and popped at `out_`. It owns nothing.
    The planted bug is a narrow count_type."""

    comptime Ptr = Pointer[Self.T, MutUntrackedOrigin]
    comptime next_index = reflect[Self.T].field_index["next"]()

    var in_: Optional[Self.Ptr]
    var out_: Optional[Self.Ptr]
    var count: Scalar[Self.count_type]

    def __init__(out self):
        self.in_ = None
        self.out_ = None
        self.count = 0

    @staticmethod
    def next_of(p: Self.Ptr) -> ref[MutUntrackedOrigin] Optional[Self.Ptr]:
        """The `next` field of p's element (a compile-time error if T has
        none, or one of another type)."""
        return rebind[Optional[Self.Ptr]](
            reflect[Self.T].field_ref[Self.next_index](p[])
        )

    def push(mut self, p: Self.Ptr):
        debug_assert(not Self.next_of(p))
        if self.in_:
            Self.next_of(self.in_.value()) = p
        else:
            self.out_ = p
        self.in_ = p
        self.count += 1

    def pop(mut self) -> Optional[Self.Ptr]:
        if not self.out_:
            return None
        var p = self.out_.value()
        self.out_ = Self.next_of(p)
        Self.next_of(p) = None
        if not self.out_:
            self.in_ = None
        self.count -= 1
        return p

    def empty(self) -> Bool:
        return self.count == 0


struct RingBufferType(Movable):
    """The model: a FIFO of values in a fixed array."""

    var buffer: List[UInt64]
    var head: Int
    var length: Int

    def __init__(out self, capacity: Int):
        self.buffer = List[UInt64](length=capacity, fill=0)
        self.head = 0
        self.length = 0

    def push(mut self, value: UInt64):
        debug_assert(self.length < len(self.buffer))
        self.buffer[(self.head + self.length) % len(self.buffer)] = value
        self.length += 1

    def pop(mut self) -> Optional[UInt64]:
        if self.length == 0:
            return None
        var value = self.buffer[self.head]
        self.head = (self.head + 1) % len(self.buffer)
        self.length -= 1
        return value

    def empty(self) -> Bool:
        return self.length == 0


# ---- the test


struct QueueActions(Copyable, Defaultable):
    """The queue's API as actions, with a weight each."""

    var push: UInt64
    var pop: UInt64
    var empty: UInt64

    def __init__(out self):
        self.push = 0
        self.pop = 0
        self.empty = 0


struct Fixture[count_type: DType](Movable):
    """A run's queue, model and items (one fresh item per push)."""

    var queue: QueueType[Item, Self.count_type]
    var model: RingBufferType
    var items: ItemPtr
    var used: Int

    def __init__(out self):
        self.queue = QueueType[Item, Self.count_type]()
        self.model = RingBufferType(N)
        self.items = unsafe_alloc[Item](N)
        self.used = 0

    def __deinit__(deinit self):
        # (items are plain data: nothing to destroy, only the storage)
        self.items.unsafe_free()


def run_action[
    W: AnyType, count_type: DType
](action: Int, mut f: Fixture[count_type], mut prng: PRNG) raises:
    """The property for one action: Zig's `switch`. A field of W with no
    case here fails to compile."""
    comptime names = reflect[W].field_names()
    comptime for i in range(reflect[W].field_count()):
        if action == i:
            comptime name = names[i]
            comptime if name == "push":
                var value = prng.int_inclusive(UInt64.max)
                var p = f.items.unsafe_offset(f.used)
                f.used += 1
                p.unsafe_write(Item(value))
                f.model.push(value)
                f.queue.push(p)
            elif name == "pop":
                var expected = f.model.pop()
                var got = f.queue.pop()
                if Bool(expected) != Bool(got):
                    raise Error("pop: the model and the queue disagree")
                if expected and expected.value() != got.value()[].value:
                    raise Error("pop: wrong value")
            elif name == "empty":
                if f.model.empty() != f.queue.empty():
                    raise Error(
                        "empty: the model says ",
                        f.model.empty(),
                        ", the queue ",
                        f.queue.empty(),
                    )
            else:
                comptime assert False, "an action with no property"


def run[
    count_type: DType = DType.uint64
](seed: UInt64, swarm: Bool) raises -> String:
    """One run of N actions: weighted by random weights (swarm) or uniform.
    Returns the weights' text."""
    var prng = PRNG(seed)
    var f = Fixture[count_type]()
    var weights = random_enum_weights[QueueActions](prng)
    for _ in range(N):
        var action: Int
        if swarm:
            action = prng.enum_weighted(weights)
        else:
            action = prng.enum_uniform[QueueActions]()
        run_action[QueueActions](action, f, prng)
    return weights_text(weights) if swarm else String("uniform")


def main() raises:
    var env = getenv("SWARM_SEED")
    var seed = UInt64(atol(env)) if env != "" else UInt64(perf_counter_ns())

    # 1. the swarm test
    for r in range(RUNS):
        var s = seed + UInt64(r)
        try:
            _ = run(s, swarm=True)
        except e:
            var p = PRNG(s)  # (the run's weights, drawn first)
            var w = random_enum_weights[QueueActions](p)
            print("FAILED: seed", s, "weights", weights_text(w))
            raise e^
    print("swarm test:", RUNS, "runs of", N, "actions, seed", seed, ": OK")

    # 2. the planted bug (an 8-bit count), uniform against swarm
    var found_uniform = 0
    var found_swarm = 0
    var example = String()
    for r in range(DEMO_RUNS):
        var s = seed + UInt64(r)
        try:
            _ = run[DType.uint8](s, swarm=False)
        except:
            found_uniform += 1
        try:
            _ = run[DType.uint8](s, swarm=True)
        except e:
            found_swarm += 1
            if not example:
                var p = PRNG(s)
                var w = random_enum_weights[QueueActions](p)
                example = String(
                    "seed ", s, ", weights ", weights_text(w), ": ", e
                )
    print(
        "planted bug (an 8-bit count): uniform choice found it in",
        found_uniform,
        "of",
        DEMO_RUNS,
        "runs, swarm testing in",
        found_swarm,
    )
    if example:
        print("  for example", example)
