# Test a project with a coding agent

This page is for a coding agent asked to test a Mojo project with
proptest, and for the person asking. The goal is real bugs, each with a
small input that shows it, plus tests that keep them fixed. It is about
how to work. For the names to use, read [The API at a
glance](../reference/at-a-glance.md) first: it lists what exists and what
doesn't, and the Mojo that models trained on older Mojo get wrong. The
method is adapted from Ephyra's guide for agents (Keles, Datadog, 2026).

A prompt to start an agent with:

```text
Let's test <my library> with proptest (https://github.com/bpr/proptest).
First read https://bpr.github.io/proptest/how-to/agents.html and
https://bpr.github.io/proptest/reference/at-a-glance.html. Then write
property tests until we find bugs; validate and triage them, and report
to me.
```

## 1. Set up

proptest needs Mojo 1.3 or later. Clone it and put it on the include
path (`mojo run -I path/to/proptest tests/test_x.mojo`), or build
`build/proptest.mojoc` with `pixi run package` in its repository. Put
the property tests where the project keeps its tests, one `test_*.mojo`
file per area, each ending with
`TestSuite.discover_tests[__functions_in_module()]().run()`. Don't
change the project's manifests or lock files without asking.

A test file takes 30 seconds to 2 minutes and 1 to 1.5 GB to compile.
Iterate on one file at a time, and don't compile many at once on a small
machine.

## 2. Decide what correct means before you generate anything

Read the docs, the types, the existing tests and their fixtures. Expected
behavior must come from the project: a sentence in its docs, a type, a
test, a standard it says it follows, or a universal rule (no crash, no
hang, no data loss, no wrong answer to a well-defined question). Write
down, for the 3 to 5 places where a bug would hurt most, the property
you will check and where it comes from. Show the user this list; if no
one is there to see it, write it to a notes file and go on.

Oracles that find bugs, roughly in order of effort:

| Oracle | Example | In proptest |
|---|---|---|
| Crash | the code aborts, overflows the stack or fails an assertion on valid input | `Settings(fork=True)` or `PROPTEST_FORK=1` turns a crash into a failure that shrinks ([Test code that crashes](crashes.md)) |
| Round trip | `parse(print(x)) == x`, `decode(encode(x)) == x` | `given` with `assert_equal` |
| Reference model | a simple, obviously correct implementation, an older version, or another implementation of the same spec | `given` comparing the two; `commands()` for stateful code ([Model-based testing](../tutorial/model-based.md)) |
| Invariant | sortedness, balance, no lost or duplicated elements, totals conserved, after every operation | a `StateMachine`'s `check_invariants` ([Stateful testing](../tutorial/stateful.md)) |
| Metamorphic | two queries that must give the same answer (with and without an index, an optimization, a rewrite) | `given` running both |

## 3. Write the generators

- **Valid by construction.** Build valid inputs with `map`, `composite`,
  `build` and `flatmap` rather than generating anything and rejecting
  most of it with `filter` or `assume`. A test that rejects too much
  fails the `filter_too_much` health check.
- **Start from the project's own inputs.** Its tests, fixtures and
  examples make good `sampled_from` lists, mixed with generated values
  through `one_of`, and good explicit examples for `check_examples`.
- **Sequences for state.** For anything stateful, generate sequences of
  operations, not single calls, and check the state after each step.
- **Check what the generator makes.** Run with
  `Settings(show_statistics=True)` and `data.event`, `data.tabulate`,
  `data.measure` or `cover` to see the shape of the inputs, and `data.cover` with
  `check_coverage` to require a share of them ([Check the distribution
  of inputs](coverage.md)). A generator that barely varies finds nothing.
- **A shrink function of your own** (`with_shrinker`) needs
  `check_shrinker` first ([Shrink with a function of your
  own](shrinking.md)).

## 4. Run

Run properties through proptest's runners, `given`, `check`,
`given_data` or the state machine runners; a hand-written loop with
its own minimizer loses shrinking, replay and the example database.
`PROPTEST_MAX_EXAMPLES` and `PROPTEST_SEED` change a run without
recompiling.

proptest tells failures apart by where they were raised. The
`std.testing` assertions and `fail(msg)` record their location;
`raise Error(...)` doesn't, so every such error counts as the same bug,
and shrinking can drift from one to another. Give each check its own
assertion. When one check catches several bugs, name them by what the
input is like, with `data.signature(name)` ([Tell bugs
apart](debugging.md#tell-bugs-apart)).

Short runs find shallow bugs. Once the properties pass a quick run, run
them longer, with several seeds, or fuzz them in the background with
`fuzz_target(...).fuzz(seconds)` ([Drive a test from a
fuzzer](fuzzing.md#fuzz-without-a-fuzzer)). `Settings(workers=n)` runs a
slow test's test cases in parallel processes.

## 5. When a property fails

1. **Reproduce** it. The example database (`.proptest/`) replays the
   failure on the next run of the same test; `Settings(reproduce=...)`
   replays it from the blob in the report. Then write the shrunk
   example as a plain test that fails on the unmodified code.
2. **Triage** it:

   | Verdict | Signs | Action |
   |---|---|---|
   | Real bug | The input is valid by the docs, and the result contradicts a sentence you can quote | Keep the test; report it |
   | Test bug | The model, the generator or the oracle is wrong | Fix the test and rerun |
   | Intended | The docs or an existing test say so | Exclude it narrowly, with a comment |
   | Environment | Version, platform, locale, time, a missing tool | Note it; don't report |

   A new oracle that fails on more than about 1% of inputs is usually
   wrong itself: reread the docs before the code.
3. **Check that it is new and current.** Compare it with earlier
   findings and with the project's open and closed issues, and
   reproduce it on the latest version before reporting it.

A `Flaky` error means the same input passed once and failed once: look
for state kept between test cases, time, or threads.

## 6. When nothing fails

A clean run is a reason to change the test, not to stop.

- **Change the generator** to make what it never makes: shapes,
  options, variants and API calls it misses. Fill one gap at a time,
  and check the statistics before and after.
- **Add an oracle on the same code.** A new oracle finds more than an
  old one given more time.
- **Check what the oracles skip.** Count the inputs each `assume`
  rejects: a `data.event` just before it shows the share in
  `show_statistics`. An exclusion added for one known bug can hide most
  inputs.
- **Steer** toward large or unusual inputs with `data.target(score)`
  ([Guide the search with targets](targeting.md)).
- **Move on.** After two rounds with no failure, test another part of
  the project.

## 7. Rules

- Never edit or delete an existing test, and never weaken a property to
  make it pass.
- Don't change the code under test to get a pass. A fix needs a
  failing test first.
- Don't file anything upstream unless the user asks. When they do,
  follow the project's contributing rules and any policy on AI-written
  text, and send anything that may be a security problem through the
  project's private channel.
- A report has the version tested, the minimal input, the commands, the
  expected and the actual output, and the sentence that says what is
  expected.

## 8. Report back

Give the user the properties written and what each checks, how many test
cases each ran, what failed and your verdict, the tests that reproduce
the failures, and what you would test next.
