# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""What the ETNA driver needs from a workload."""

from proptest import ConjectureData

comptime GEN_BESPOKE = 0
"""Generate valid inputs directly (ETNA's "bespoke" or "correct"
generators: a tree built by inserting random keys, a well-typed term)."""
comptime GEN_TYPED = 1
"""Generate any value of the type and reject the invalid ones with
`assume` (ETNA's "type-based" generators)."""


@fieldwise_init
struct Task(Copyable):
    """A property that fails with a mutant (a bug inserted into the
    implementation), and an input that shows it (ETNA's witness, as an
    S-expression; empty for none)."""

    var mutant: Int
    var property: Int
    var witness: String


trait Workload:
    """An implementation with numbered mutants (0: the correct one),
    numbered properties, and generators for the properties' inputs."""

    comptime Args: Copyable & Deinitable
    """A property's inputs."""

    @staticmethod
    def name() -> String:
        ...

    @staticmethod
    def mutants() -> List[String]:
        """Mutant names, by number; mutant 0 is "none"."""
        ...

    @staticmethod
    def properties() -> List[String]:
        ...

    @staticmethod
    def tasks() raises -> List[Task]:
        ...

    @staticmethod
    def draw(
        generator: Int, property: Int, mut data: ConjectureData
    ) raises -> Self.Args:
        """The property's inputs, drawn with `GEN_BESPOKE` or
        `GEN_TYPED`."""
        ...

    @staticmethod
    def size(args: Self.Args) raises -> Int:
        """The size of the inputs, for comparing shrinkers (`etna
        shrink`)."""
        raise Error(String(Self.name(), ": no size or shrinker"))

    @staticmethod
    def shrink(args: Self.Args) raises -> List[Self.Args]:
        """Smaller inputs, most promising first: a value-level shrinker
        (for `with_shrinker`)."""
        raise Error(String(Self.name(), ": no size or shrinker"))

    @staticmethod
    def parse(property: Int, witness: String) raises -> Self.Args:
        """The property's inputs, read from a witness."""
        ...

    @staticmethod
    def check(
        property: Int, mutant: Int, mut args: Self.Args
    ) raises -> Optional[Bool]:
        """Whether the property holds for `args` with the mutant, or None
        when `args` fails its precondition."""
        ...


def index_of(names: List[String], name: String) raises -> Int:
    for i in range(len(names)):
        if names[i] == name:
            return i
    raise Error(String("unknown name: ", name))
