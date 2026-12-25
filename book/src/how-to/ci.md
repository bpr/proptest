# Run proptest in CI

Property tests run as ordinary Mojo test programs, so a CI job runs them
the way it runs any other test. A few settings are worth choosing
deliberately for CI.

## The CI profile

On a CI server, proptest changes a few defaults by itself, as Hypothesis
does with its `ci` profile. It recognizes a CI server from the environment
variables CI services set: `CI` (GitHub Actions, GitLab, Travis CI and most
others), `GITHUB_ACTIONS`, `CIRCLECI`, `BUILDKITE`, `TF_BUILD` (Azure
Pipelines), and a few more listed in the
[settings reference](../reference/settings.md#environment-variables).
There, for every setting a test leaves at its default:

- **No database.** Nothing is kept between CI jobs, so the database
  would only add files.
- **No deadline.** Shared CI machines are slower and noisier than a
  workstation, so a deadline that holds locally fails there for no
  reason.
- **A reproduce blob in every failure report** (`print_blob=True`), so a
  failure seen only in CI can be replayed locally with `reproduce=`.
- **No `too_slow` health check**, for the same reason as the deadline.

A setting given in the code, or by a `PROPTEST_*` variable, wins:
`PROPTEST_DATABASE=.proptest/examples` keeps the database in CI, for a CI
service that caches it between runs.

`PROPTEST_PROFILE=ci` applies the profile anywhere, to try it locally,
and `PROPTEST_PROFILE=default` keeps it off on a CI server, for a test
suite that checks deadlines or the database itself.

## Decide between fresh and repeatable runs

Unlike Hypothesis's CI profile, proptest's keeps a fresh random seed for
each run. Each CI run explores new inputs, and over time the suite tests
far more than any single run does. A failure that appears in CI shows its
example in the log and a blob to reproduce it.

If you need every run to be identical (for a release check, say),
`Settings(derandomize=True)` derives each test's seed from the test, or
`PROPTEST_SEED=1234` fixes the seed for every test that doesn't set one.

## Run more examples

CI machines can afford more examples than a developer's edit-test loop.
`PROPTEST_MAX_EXAMPLES` raises `max_examples` for every test that leaves it
at the default:

```sh
PROPTEST_MAX_EXAMPLES=1000 mojo run -I . tests/test_parser.mojo
```

A nightly job with a much larger number is a cheap way to find rare bugs.

## Watch the deadline elsewhere

The CI profile turns the deadline off only where proptest recognizes a CI
server. On other slow machines, give slow tests an explicit `deadline`
(or `None`).

## Check the environment variables

A malformed `PROPTEST_*` value, say `PROPTEST_MAX_EXAMPLES=1e4` or
`PROPTEST_VERBOSITY=loud`, fails each test with an `InvalidArgument` error
naming the variable, rather than being ignored, so a typo in a CI
configuration doesn't quietly run the default settings.

With `PROPTEST_VERBOSITY=verbose`, each failure report also includes the
seed, at the cost of more output for passing tests.

## Using proptest from a pixi project

Add [Mojo Forge](https://prefix.dev/channels/mojo-forge) (`https://forge.mojolang.org`)
to `channels` in `pixi.toml` and depend on `proptest`:

```toml
[workspace]
channels = [
    "https://conda.modular.com/max",
    "https://forge.mojolang.org",
    "conda-forge",
]

[dependencies]
mojo = ">=1.3.0"
proptest = "*"
```

Mojo finds the installed package automatically without an `-I` flag. To
test against an unreleased checkout instead, put it on the include path:

```toml
[tasks]
test = "mojo run -I ../proptest tests/test_all.mojo"
```
