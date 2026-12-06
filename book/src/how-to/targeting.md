# Guide the search with targets

Random generation is good at finding bugs that many inputs trigger, and
bad at finding ones that only extreme inputs trigger: very large totals,
very deep nesting, long-running operations. *Targeted* property-based
testing helps. The test reports a score, and proptest searches for inputs
that make the score larger (Hypothesis's `target()`).

## Report a score

In a `given_data` test, call `data.target(score, label)`:

```mojo
from proptest import given_data, lists, integers, ConjectureData, Settings

def main():
    def prop(mut data: ConjectureData) raises:
        var xs = data.draw(lists(integers(0, 1000), max_size=10), "xs")
        var total = 0
        for x in xs:
            total += x
        data.target(Float64(total), "sum")
        if total > 9000:
            raise Error(String("sum is ", total))

    try:
        given_data(prop, Settings(database=None, max_examples=1000))
    except e:
        print(e)
```

```text
Falsifying example (target.mojo:14:19):
    Draw 1 (xs): [1, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000]
sum is 9001
```

The bug needs a list whose sum exceeds 9000: ten elements, nine of them
almost at the maximum. Random lists of this kind are almost never that big.
In 50 runs of this test, proptest found the failure in all 50 with the
target, and in none without it (`Phases(target=False)`).

Targeting needs a budget. With the default `max_examples=100`, the same
test found the failure in only 1 run of 50, and with 250 in 13.

## How it works

Targeting spends at most half of `max_examples`, as in Hypothesis. With
fewer than 1000 examples, once half have been generated, proptest runs a
*target phase* that lasts for the rest of the run. With 1000 or more, it
starts after 200 examples and alternates short target phases with
generation, for as long as they keep raising scores.

In a target phase, for each label, proptest takes the input with the
highest score and hill-climbs from it. Starting from the last choice
that made it, it searches for the largest change to each number,
boolean or byte string, up and then down, that doesn't lower the score.
It keeps changes that raise the score, and those that leave it the same
without making the input longer. With the example database enabled, it
also keeps a Pareto front of the best inputs across labels between runs.

## Tips

- Use a score that rises steadily as inputs approach the bug: a size,
  a count, an error magnitude, an elapsed time. A score that's 0 or 1
  gives the hill climber nothing to follow.
- Use a separate `label` for each score; each is maximized separately.
- Give targeted tests a larger `max_examples`, such as 1000: the hill
  climber needs many test cases, and gets at most half of them.
- Targeting complements a test's assertions; it doesn't replace them.
  The score only steers the search towards inputs that might fail.
- `Phases(target=False)` turns the target phase off.
