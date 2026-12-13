# Model-based testing with commands (RapidCheck's rc::state).

from std.testing import TestSuite, assert_equal, assert_true, assert_false

from proptest import *


def fast() -> Settings:
    return Settings(database=None, max_examples=200)


# ---- a key-value store, correct or with a bug


struct KvStore(Defaultable, Movable):
    """A store that, with `buggy`, forgets a key's new value when the key
    is overwritten after the store has held three keys."""

    var keys: List[Int]
    var values: List[Int]
    var buggy: Bool
    var peak: Int

    def __init__(out self):
        self = Self(buggy=False)

    def __init__(out self, *, buggy: Bool):
        self.keys = []
        self.values = []
        self.buggy = buggy
        self.peak = 0

    def put(mut self, k: Int, v: Int):
        for i in range(len(self.keys)):
            if self.keys[i] == k:
                if not (self.buggy and self.peak >= 3):
                    self.values[i] = v
                return
        self.keys.append(k)
        self.values.append(v)
        self.peak = max(self.peak, len(self.keys))

    def get(self, k: Int) -> Optional[Int]:
        for i in range(len(self.keys)):
            if self.keys[i] == k:
                return self.values[i]
        return None

    def remove(mut self, k: Int):
        for i in range(len(self.keys)):
            if self.keys[i] == k:
                _ = self.keys.pop(i)
                _ = self.values.pop(i)
                return


comptime KvModel = Dict[Int, Int]


@fieldwise_init
struct Put(Command):
    comptime Model = KvModel
    comptime Sut = KvStore
    var key: Int
    var value: Int

    @staticmethod
    def generate(model: KvModel, mut data: ConjectureData) raises -> Self:
        return Self(data.draw(integers(0, 9)), data.draw(integers(0, 9)))

    def next_state(self, mut model: KvModel) raises:
        model[self.key] = self.value

    def run(self, model: KvModel, mut sut: KvStore) raises:
        sut.put(self.key, self.value)

    def write_to(self, mut writer: Some[Writer]):
        writer.write("Put(", self.key, ", ", self.value, ")")


@fieldwise_init
struct Get(Command):
    comptime Model = KvModel
    comptime Sut = KvStore
    var key: Int

    @staticmethod
    def generate(model: KvModel, mut data: ConjectureData) raises -> Self:
        # a key the model holds
        var keys = List[Int]()
        for k in model.keys():
            keys.append(k)
        if len(keys) == 0:
            return Self(0)
        return Self(data.draw(sampled_from(keys^)))

    def precondition(self, model: KvModel) raises -> Bool:
        return self.key in model

    def run(self, model: KvModel, mut sut: KvStore) raises:
        var got = sut.get(self.key)
        assert_true(Bool(got), "key missing")
        assert_equal(got.value(), model[self.key])

    def write_to(self, mut writer: Some[Writer]):
        writer.write("Get(", self.key, ")")


@fieldwise_init
struct Remove(Command):
    comptime Model = KvModel
    comptime Sut = KvStore
    var key: Int

    @staticmethod
    def generate(model: KvModel, mut data: ConjectureData) raises -> Self:
        return Self(data.draw(integers(0, 9)))

    def next_state(self, mut model: KvModel) raises:
        _ = model.pop(self.key, 0)

    def run(self, model: KvModel, mut sut: KvStore) raises:
        sut.remove(self.key)
        assert_false(Bool(sut.get(self.key)))

    def write_to(self, mut writer: Some[Writer]):
        writer.write("Remove(", self.key, ")")


# ---- tests


def test_correct_store_passes() raises:
    check_commands[Put, Get, Remove](KvModel(), fast())


def test_programs_are_valid_for_the_model() raises:
    def prop(program: Commands[Put, Get, Remove]) raises:
        assert_true(program.is_valid(KvModel()))
        assert_true(len(program) <= 50)
        # every Get is for a key the model holds at that point
        var model = KvModel()
        program.apply_all(model)

    given(commands[Put, Get, Remove](KvModel()), prop, fast())


def test_finds_and_shrinks_the_bug() raises:
    def prop(program: Commands[Put, Get, Remove]) raises:
        var store = KvStore(buggy=True)
        program.run(KvModel(), store)

    def run() raises:
        given(
            commands[Put, Get, Remove](KvModel()),
            prop,
            Settings(database=None, max_examples=1000),
        )

    var msg = expect_failure(run)
    # three distinct keys, an overwrite, a read of that key. Usually
    # exactly that; sometimes a Remove survives, because Get picks its key
    # by position in the model, so deleting an earlier step changes the key.
    # The overwrite usually writes the 1 ([Put(0, 0), ..., Put(0, 1),
    # Get(0)]), but in about one run in thirty the 1 stays on the first
    # write ([Put(0, 1), ..., Put(0, 0), Get(0)]): moving it takes
    # redistribute_numeric_pairs, which looks only 4 choices ahead, as in
    # Hypothesis.
    assert_true(", 1), Get(" in msg or ", 0), Get(" in msg, msg)
    assert_equal(msg.count(", 1)"), 1, msg)
    assert_true(msg.count("Put(") >= 4, msg)
    assert_equal(msg.count("Get("), 1, msg)
    assert_true(msg.count("Remove(") <= 1, msg)


def test_differential_two_implementations() raises:
    # the same program against two stores, compared after every run
    def prop(program: Commands[Put, Get, Remove]) raises:
        var a = KvStore()
        var b = KvStore()
        program.run(KvModel(), a)
        program.run(KvModel(), b)
        for k in range(10):
            assert_equal(a.get(k), b.get(k))

    given(commands[Put, Get, Remove](KvModel()), prop, fast())


def test_run_commands_inside_a_property() raises:
    # the initial state is generated, and the store built to match it
    def test(mut data: ConjectureData) raises:
        var start = KvModel()
        var store = KvStore()
        for k in range(data.draw(integers(0, 3))):
            start[k] = k
            store.put(k, k)
        run_commands[Put, Get, Remove](start, store, data)

    given_data(test, fast())


def test_weights_and_max_commands() raises:
    var puts = 0
    var total = 0

    def mostly_puts(
        program: Commands[Put, Get, Remove]
    ) raises {mut puts, mut total}:
        assert_true(len(program) <= 5)
        for k in range(len(program)):
            total += 1
            if program.steps[k].isa[Put]():
                puts += 1

    given(
        commands[Put, Get, Remove](
            KvModel(), weights=[20, 1, 1], max_commands=5
        ),
        mostly_puts,
        fast(),
    )
    assert_true(total > 100 and puts * 10 > total * 7, String(puts, "/", total))


def test_bad_weights() raises:
    var msg = String()
    try:
        _ = commands[Put, Get, Remove](KvModel(), weights=[1, 1])
    except e:
        msg = String(e)
    assert_true("commands() got 2 weights for 3 command types" in msg, msg)


# ---- fuzzing with a model fingerprint

comptime DEEP = 12


struct DeepStack(Defaultable, Movable):
    """A stack that loses an item when popped back below depth 12."""

    var items: List[Int]

    def __init__(out self):
        self.items = []

    def pop(mut self) raises:
        _ = self.items.pop()
        if len(self.items) == DEEP - 1:
            raise Error("lost an item at depth ", DEEP)


@fieldwise_init
struct SPush(Command):
    comptime Model = Int
    comptime Sut = DeepStack
    var x: Int

    @staticmethod
    def generate(model: Int, mut data: ConjectureData) raises -> Self:
        return Self(data.draw(integers(0, 9)))

    def next_state(self, mut model: Int) raises:
        model += 1

    def run(self, model: Int, mut sut: DeepStack) raises:
        sut.items.append(self.x)

    def write_to(self, mut writer: Some[Writer]):
        writer.write("SPush(", self.x, ")")


@fieldwise_init
struct SPop(Command):
    comptime Model = Int
    comptime Sut = DeepStack

    @staticmethod
    def generate(model: Int, mut data: ConjectureData) raises -> Self:
        return Self()

    def precondition(self, model: Int) raises -> Bool:
        return model > 0

    def next_state(self, mut model: Int) raises:
        model -= 1

    def run(self, model: Int, mut sut: DeepStack) raises:
        sut.pop()

    def write_to(self, mut writer: Some[Writer]):
        writer.write("SPop()")


@fieldwise_init
struct SClear(Command):
    comptime Model = Int
    comptime Sut = DeepStack

    @staticmethod
    def generate(model: Int, mut data: ConjectureData) raises -> Self:
        return Self()

    def next_state(self, mut model: Int) raises:
        model = 0

    def run(self, model: Int, mut sut: DeepStack) raises:
        sut.items.clear()

    def write_to(self, mut writer: Some[Writer]):
        writer.write("SClear()")


def stack_depth(model: Int) raises -> UInt64:
    return UInt64(model)


def test_a_fingerprint_guides_fuzzing_to_deep_states() raises:
    # Pop and Clear keep a random program shallow; with the depth as the
    # fingerprint, each new depth is coverage, and the fuzz loop reaches
    # depth 12 in about 800 inputs (about 8_000 without).
    def prop(program: Commands[SPush, SPop, SClear]) raises:
        var sut = DeepStack()
        program.run(0, sut)

    var target = fuzz_target(
        commands[SPush, SPop, SClear](0, fingerprint=stack_depth),
        prop,
        Settings(database=None, seed=UInt64(1)),
    )
    var msg = String()
    try:
        _ = target.fuzz(max_inputs=4000)
    except e:
        msg = String(e)
    assert_true("lost an item" in msg, msg)
    # shrunk to twelve pushes and a pop
    assert_true("SPush(0), SPop()]" in msg, msg)


def test_a_fingerprint_records_states_and_commands_as_features() raises:
    def prop(mut data: ConjectureData) raises:
        _ = data.draw(
            commands[SPush, SPop, SClear](
                0, weights=[1, 1, 1], fingerprint=stack_depth
            )
        )
        # the initial state, then a state and a (state, command) per step
        assert_true(len(data.features) % 2 == 1)

    given_data(prop, fast())


# ---- a shrinking plateau (from testing a B-tree's range())
#
# A sorted set whose range() treats an exclusive upper bound as inclusive.
# The first failure is a long program; once delete_spans cuts it down,
# lower_and_bump used to lower insert_many's count one step per shrink,
# keeping its turn until max_shrinks ran out (count around 500 on these
# seeds). Minimal: [insert(1), range(0, 1, False, False)].

comptime PLATEAU_KEY_MAX = 1936


struct SortedSet(Defaultable, Movable):
    var keys: List[Int]

    def __init__(out self):
        self.keys = []

    def insert(mut self, k: Int):
        if k not in self.keys:
            self.keys.append(k)
            sort(self.keys)

    def remove(mut self, k: Int):
        for i in range(len(self.keys)):
            if self.keys[i] == k:
                _ = self.keys.pop(i)
                return

    def range(self, lo: Int, hi: Int, lo_inc: Bool, hi_inc: Bool) -> List[Int]:
        var out = List[Int]()
        for k in self.keys:
            var above = k > lo or (lo_inc and k == lo)
            var below = k < hi or (not hi_inc and k == hi)  # bug: `not`
            if above and below:
                out.append(k)
        return out^


def _set_insert(mut model: List[Int], k: Int):
    if k not in model:
        model.append(k)
        sort(model)


@fieldwise_init
struct SInsert(Command):
    comptime Model = List[Int]
    comptime Sut = SortedSet
    var key: Int

    @staticmethod
    def generate(model: List[Int], mut data: ConjectureData) raises -> Self:
        return Self(data.draw(integers(0, PLATEAU_KEY_MAX)))

    def next_state(self, mut model: List[Int]) raises:
        _set_insert(model, self.key)

    def run(self, model: List[Int], mut sut: SortedSet) raises:
        sut.insert(self.key)

    def write_to(self, mut writer: Some[Writer]):
        writer.write("insert(", self.key, ")")


@fieldwise_init
struct SInsertMany(Command):
    comptime Model = List[Int]
    comptime Sut = SortedSet
    var start: Int
    var count: Int
    var stride: Int

    @staticmethod
    def generate(model: List[Int], mut data: ConjectureData) raises -> Self:
        return Self(
            data.draw(integers(0, PLATEAU_KEY_MAX)),
            data.draw(integers(0, 968)),
            data.draw(integers(1, 50)),
        )

    def key(self, i: Int) -> Int:
        return (self.start + i * self.stride) % (PLATEAU_KEY_MAX + 1)

    def next_state(self, mut model: List[Int]) raises:
        for i in range(self.count):
            _set_insert(model, self.key(i))

    def run(self, model: List[Int], mut sut: SortedSet) raises:
        for i in range(self.count):
            sut.insert(self.key(i))

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "insert_many(", self.start, ", ", self.count, ", ", self.stride, ")"
        )


@fieldwise_init
struct SRemove(Command):
    comptime Model = List[Int]
    comptime Sut = SortedSet
    var key: Int

    @staticmethod
    def generate(model: List[Int], mut data: ConjectureData) raises -> Self:
        if len(model) > 0 and data.draw(booleans()):
            return Self(data.draw(sampled_from(model.copy())))
        return Self(data.draw(integers(0, PLATEAU_KEY_MAX)))

    def next_state(self, mut model: List[Int]) raises:
        for i in range(len(model)):
            if model[i] == self.key:
                _ = model.pop(i)
                return

    def run(self, model: List[Int], mut sut: SortedSet) raises:
        sut.remove(self.key)

    def write_to(self, mut writer: Some[Writer]):
        writer.write("remove(", self.key, ")")


@fieldwise_init
struct SRange(Command):
    comptime Model = List[Int]
    comptime Sut = SortedSet
    var lo: Int
    var hi: Int
    var lo_inc: Bool
    var hi_inc: Bool

    @staticmethod
    def generate(model: List[Int], mut data: ConjectureData) raises -> Self:
        return Self(
            data.draw(integers(-1, PLATEAU_KEY_MAX + 1)),
            data.draw(integers(-1, PLATEAU_KEY_MAX + 1)),
            data.draw(booleans()),
            data.draw(booleans()),
        )

    def next_state(self, mut model: List[Int]) raises:
        pass

    def run(self, model: List[Int], mut sut: SortedSet) raises:
        var want = List[Int]()
        for k in model:
            var above = k > self.lo or (self.lo_inc and k == self.lo)
            var below = k < self.hi or (self.hi_inc and k == self.hi)
            if above and below:
                want.append(k)
        assert_equal(
            sut.range(self.lo, self.hi, self.lo_inc, self.hi_inc), want
        )

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "range(",
            self.lo,
            ", ",
            self.hi,
            ", ",
            self.lo_inc,
            ", ",
            self.hi_inc,
            ")",
        )


def test_lower_and_bump_does_not_creep_to_max_shrinks() raises:
    def prop(program: Commands[SInsert, SInsertMany, SRemove, SRange]) raises:
        var sut = SortedSet()
        program.run(List[Int](), sut)

    # seeds where the old schedule stalled with count around 500
    for seed in [11, 25, 41]:

        def run() raises {seed}:
            given(
                commands[SInsert, SInsertMany, SRemove, SRange](
                    List[Int](), weights=[12, 2, 5, 2], max_commands=400
                ),
                prop,
                Settings(database=None, seed=UInt64(seed)),
            )

        var msg = expect_failure(run)
        assert_true(
            "given([insert(1), range(0, 1, False, False)])" in msg
            or "given([insert_many(0, 1, 1), range(0, 0, True, False)])" in msg,
            msg,
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
