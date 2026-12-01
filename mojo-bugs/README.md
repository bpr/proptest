# Mojo bugs found while fuzzing (not filed)

Bugs that proptest's fuzzers (`examples/decl_fuzz`, `examples/compiler_fuzz`,
`examples/abi_fuzz`) or other testing turn up are recorded here, not filed on
modular/modular: the Mojo team has said it isn't interested in fuzzer
violations, only in bugs that bite practical code. One may be filed by hand
if it turns out to affect real code.

Each bug is a directory under `unfiled/`, named for the bug
(`unfiled/<short-name>/`), holding:

- `README.md`: a one-line title, what goes wrong (actual and expected), the
  exact command, the Mojo version(s) it reproduces on, which fuzzer and
  seed found it, and any workaround the generators use (with its env var).
- `repro.mojo` (and any other files): the smallest program showing it.

When a new nightly fixes a bug, note the version in its README and remove
the generator's workaround; delete the directory once nothing depends on it.
