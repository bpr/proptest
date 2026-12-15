# ===----------------------------------------------------------------------=== #
# proptest: property-based testing for Mojo.
# Inspired by Hypothesis (https://github.com/HypothesisWorks/hypothesis). MIT License; see LICENSE.
# ===----------------------------------------------------------------------=== #
"""Statistics of a test run: events, tables, measurements and coverage
requirements.

Events are Hypothesis's (`data.event(...)`, reported by
`--hypothesis-show-statistics`); tables and coverage come from
QuickCheck's `tabulate`, `cover` and `checkCoverage`; measurements from
PropEr's `measure`. They are collected
over the generate phase only, like Hypothesis's statistics, so replays and
shrinking don't skew them.

Coverage is checked as QuickCheck does (`Test.QuickCheck.Test`,
`sufficientlyCovered`/`insufficientlyCovered`): after `n` valid examples,
of which `k` met a requirement of fraction `p`, the requirement is
satisfied once the lower end of the Wilson score interval for `k/n` is at
least `tolerance * p`, and failed once its upper end is below `p`, each at
error rate `1 / certainty`.
"""

from std.math import sqrt, erfc, floor, log10, isnan, isinf

from proptest.internal.data import ConjectureResult, Status
from proptest.internal.floats import pos_inf
from proptest.settings import Confidence

comptime COVERAGE_UNDECIDED = 0
comptime COVERAGE_SUFFICIENT = 1
comptime COVERAGE_INSUFFICIENT = 2


def _normal_cdf(z: Float64) -> Float64:
    return 0.5 * erfc(-z / sqrt(2.0))


def inverse_normal_cdf(p: Float64) -> Float64:
    """The `z` with `P(Z <= z) = p` for a standard normal `Z` (bisection;
    only used a handful of times per run)."""
    var lo = -40.0
    var hi = 40.0
    for _ in range(200):
        var mid = (lo + hi) / 2
        if _normal_cdf(mid) < p:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def wilson(k: Int, n: Int, z: Float64) -> Float64:
    """One end of the Wilson score interval for `k` successes in `n`
    trials (the lower end for negative `z`)."""
    var nf = Float64(n)
    var p = Float64(k) / nf
    return (
        p
        + z * z / (2 * nf)
        + z * sqrt(p * (1 - p) / nf + z * z / (4 * nf * nf))
    ) / (1 + z * z / nf)


def _percent(k: Int, n: Int) -> String:
    var x = 100.0 * Float64(k) / Float64(max(n, 1))
    var hundredths = Int(x * 100 + 0.5)
    var cents = hundredths % 100
    var frac = String(cents) if cents >= 10 else String("0", cents)
    return String(hundredths // 100, ".", frac, "%")


def _number(x: Float64) -> String:
    """`x` to about four significant digits, without a trailing `.0`."""
    if isnan(x) or isinf(x):
        return String(x)
    var a = abs(x)
    if a >= 1e15 or (a > 0 and a < 1e-9):
        return String(x)
    var decimals = 0
    if a > 0:
        decimals = max(0, 3 - Int(floor(log10(a))))
    var scale = 1
    for _ in range(decimals):
        scale *= 10
    var n = Int(a * Float64(scale) + 0.5)
    var out = String("-") if x < 0 and n != 0 else String()
    out += String(n // scale)
    var frac = n % scale
    if frac != 0:
        while frac % 10 == 0:  # drop trailing zeros
            frac //= 10
            decimals -= 1
        var digits = String(frac)
        out += String(".", "0" * (decimals - digits.byte_length()), digits)
    return out^


comptime MAX_MEASURE_SAMPLES = 10_000
"""How many of a measurement's numbers `Measure` keeps for its median
and 90th percentile; past that it keeps a uniform random sample."""


def _mix(x: UInt64) -> UInt64:
    """splitmix64's output function: a fixed scrambling of `x`."""
    var z = x + 0x9E3779B97F4A7C15
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
    return z ^ (z >> 31)


struct Measure(Copyable, Writable):
    """A summary of the numbers recorded under one name with
    `ConjectureData.measure`: their count, sum and extremes, exactly, and
    a sample of at most `MAX_MEASURE_SAMPLES` of them (all of them up to
    that, then a reservoir sample) for the quantiles. NaN is counted but
    left out of the rest."""

    var count: Int
    """Numbers recorded, NaN excluded."""
    var nan: Int
    var sum: Float64
    var min: Float64
    var max: Float64
    var samples: List[Float64]

    def __init__(out self):
        self.count = 0
        self.nan = 0
        self.sum = 0.0
        self.min = pos_inf()
        self.max = -pos_inf()
        self.samples = List[Float64]()

    def add(mut self, x: Float64):
        if isnan(x):
            self.nan += 1
            return
        self.count += 1
        self.sum += x
        self.min = min(self.min, x)
        self.max = max(self.max, x)
        if len(self.samples) < MAX_MEASURE_SAMPLES:
            self.samples.append(x)
            return
        # Algorithm R, with a fixed hash standing in for the random
        # numbers so that runs are reproducible
        var j = Int(_mix(UInt64(self.count)) % UInt64(self.count))
        if j < MAX_MEASURE_SAMPLES:
            self.samples[j] = x

    def merge(mut self, other: Measure):
        """Add `other`'s numbers. Past `MAX_MEASURE_SAMPLES`, the merged
        sample takes from each side in proportion to its count."""
        var total = self.count + other.count
        if len(self.samples) + len(other.samples) <= MAX_MEASURE_SAMPLES:
            self.samples += other.samples.copy()
        elif total > 0:
            var mine = Int(
                Float64(MAX_MEASURE_SAMPLES)
                * Float64(self.count)
                / Float64(total)
                + 0.5
            )
            mine = min(mine, len(self.samples))
            var theirs = min(MAX_MEASURE_SAMPLES - mine, len(other.samples))
            var merged = List[Float64](capacity=mine + theirs)
            _take_evenly(self.samples, mine, merged)
            _take_evenly(other.samples, theirs, merged)
            self.samples = merged^
        self.count = total
        self.nan += other.nan
        self.sum += other.sum
        self.min = min(self.min, other.min)
        self.max = max(self.max, other.max)

    def mean(self) -> Float64:
        return self.sum / Float64(self.count) if self.count > 0 else 0.0

    def quantile(self, q: Float64) -> Float64:
        """The `q` quantile of the sample (0 <= q <= 1), interpolating
        between neighbors (Hyndman and Fan's type 7, the default of R
        and NumPy)."""
        var n = len(self.samples)
        if n == 0:
            return 0.0
        var xs = self.samples.copy()
        sort(xs)
        var h = Float64(n - 1) * q
        var lo = Int(floor(h))
        var hi = min(lo + 1, n - 1)
        return xs[lo] + (h - Float64(lo)) * (xs[hi] - xs[lo])

    def write_to(self, mut writer: Some[Writer]):
        if self.count == 0:
            writer.write("all NaN")
        else:
            writer.write(
                "min ",
                _number(self.min),
                ", median ",
                _number(self.quantile(0.5)),
                ", mean ",
                _number(self.mean()),
                ", 90th percentile ",
                _number(self.quantile(0.9)),
                ", max ",
                _number(self.max),
            )
            if self.nan > 0:
                writer.write(", and ", self.nan, " NaN")


def _take_evenly(xs: List[Float64], k: Int, mut out: List[Float64]):
    """Append `k` elements of `xs`, evenly spaced."""
    var n = len(xs)
    for i in range(k):
        out.append(xs[i * n // k])


struct Statistics(Copyable, Writable):
    """What the generate phase of a run saw."""

    var cases: Int
    """Test cases run, whatever their outcome."""
    var valid: Int
    """Test cases that passed (tables and coverage count only these)."""
    var invalid: Int
    var overrun: Int
    var events: Dict[String, Int]
    """Number of test cases that recorded each event."""
    var event_order: List[String]
    var tables: Dict[String, Dict[String, Int]]
    """For each table, how often each value was recorded."""
    var table_order: List[String]
    var measures: Dict[String, Measure]
    """The numbers recorded under each name with `measure`."""
    var measure_order: List[String]
    var cover_required: Dict[String, Float64]
    """Required percentage of valid test cases, per coverage label."""
    var cover_hits: Dict[String, Int]
    var cover_order: List[String]

    def __init__(out self):
        self.cases = 0
        self.valid = 0
        self.invalid = 0
        self.overrun = 0
        self.events = Dict[String, Int]()
        self.event_order = List[String]()
        self.tables = Dict[String, Dict[String, Int]]()
        self.table_order = List[String]()
        self.measures = Dict[String, Measure]()
        self.measure_order = List[String]()
        self.cover_required = Dict[String, Float64]()
        self.cover_hits = Dict[String, Int]()
        self.cover_order = List[String]()

    def record(mut self, r: ConjectureResult) raises:
        """Count one test case."""
        if r.status == Status.INTERESTING:
            return
        self.cases += 1
        var seen = Dict[String, Bool]()
        for e in r.events:
            if e in seen:
                continue
            seen[e] = True
            if e not in self.events:
                self.events[e] = 0
                self.event_order.append(e)
            self.events[e] += 1
        if r.status == Status.INVALID:
            self.invalid += 1
            return
        if r.status == Status.OVERRUN:
            self.overrun += 1
            return
        self.valid += 1
        for entry in r.table_entries:
            if entry[0] not in self.tables:
                self.tables[entry[0]] = Dict[String, Int]()
                self.table_order.append(entry[0])
            ref t = self.tables[entry[0]]
            if entry[1] not in t:
                t[entry[1]] = 0
            t[entry[1]] += 1
        for m in r.measurements:
            if m[0] not in self.measures:
                self.measures[m[0]] = Measure()
                self.measure_order.append(m[0])
            self.measures[m[0]].add(m[1])
        for item in r.covers.items():
            if item.key not in self.cover_required:
                self.cover_required[item.key] = item.value
                self.cover_hits[item.key] = 0
                self.cover_order.append(item.key)
            if item.key in r.covered:
                self.cover_hits[item.key] += 1

    def coverage_verdict(self, confidence: Confidence) raises -> Int:
        """Whether every coverage requirement is met, some isn't, or it
        can't be told yet, at the error rate `1 / confidence.certainty`."""
        if len(self.cover_order) == 0 or self.valid == 0:
            return COVERAGE_UNDECIDED
        var a = 1.0 / confidence.certainty
        var z_low = inverse_normal_cdf(a / 2)
        var z_high = inverse_normal_cdf(1 - a / 2)
        var all_sufficient = True
        for label in self.cover_order:
            var p = self.cover_required[label] / 100
            var k = self.cover_hits[label]
            if wilson(k, self.valid, z_high) < p:
                return COVERAGE_INSUFFICIENT
            if wilson(k, self.valid, z_low) < confidence.tolerance * p:
                all_sufficient = False
        return COVERAGE_SUFFICIENT if all_sufficient else COVERAGE_UNDECIDED

    def under_covered(self, tolerance: Float64) raises -> List[String]:
        """Labels whose observed share is below `tolerance` times the
        requirement, as report lines."""
        var out = List[String]()
        for label in self.cover_order:
            var p = self.cover_required[label]
            var k = self.cover_hits[label]
            if 100.0 * Float64(k) < tolerance * p * Float64(self.valid):
                out.append(
                    String(
                        "only ",
                        _percent(k, self.valid),
                        " ",
                        label,
                        " (in ",
                        self.valid,
                        " examples), but expected ",
                        p,
                        "%",
                    )
                )
        return out^

    def write_to(self, mut writer: Some[Writer]):
        writer.write(
            "  - ",
            self.valid,
            " passing, ",
            self.invalid,
            " invalid and ",
            self.overrun,
            " overrun examples (generate phase)\n",
        )
        try:
            if len(self.event_order) > 0:
                writer.write("  - Events:\n")
                for e in self.event_order:
                    writer.write(
                        "    * ", _percent(self.events[e], self.cases), ", ", e
                    )
                    writer.write("\n")
            for name in self.table_order:
                ref t = self.tables[name]
                var total = 0
                for item in t.items():
                    total += item.value
                writer.write("  - ", name, " (", total, " values):\n")
                # most frequent first
                var keys = List[String]()
                for item in t.items():
                    var j = len(keys)
                    while j > 0 and t[keys[j - 1]] < item.value:
                        j -= 1
                    keys.insert(j, item.key)
                for key in keys:
                    writer.write(
                        "    * ", _percent(t[key], total), ", ", key, "\n"
                    )
            for name in self.measure_order:
                ref m = self.measures[name]
                writer.write(
                    "  - ", name, " (", m.count + m.nan, " values): ", m, "\n"
                )
            if len(self.cover_order) > 0:
                writer.write("  - Coverage:\n")
                for label in self.cover_order:
                    writer.write(
                        "    * ",
                        _percent(self.cover_hits[label], self.valid),
                        " ",
                        label,
                        " (required ",
                        self.cover_required[label],
                        "%)\n",
                    )
        except:
            pass
