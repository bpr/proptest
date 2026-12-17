# CLAUDE.md

> **Note:** Core project architecture and coding standards are defined in [AGENTS.md](./AGENTS.md).

@AGENTS.md

## Commands

```sh
pixi install
pixi run test                                   # every tests/test_*.mojo, 2 at a time, 8 GB each (PROPTEST_JOBS, PROPTEST_MEM_MAX)
pixi run -e mojo14 test                         # the same with the Mojo 1.4 nightly (any task takes -e mojo14)
bash tests/run_all.sh tests/test_engine.mojo    # one file (inside `pixi shell`)
pixi run mojo run -I . tests/test_engine.mojo   # same, without the env vars
pixi run examples
pixi run package                                # build/proptest.mojoc
pixi run test-numojo                            # extras/ (needs NuMojo; see extras/run_tests.sh)
pixi run gen-unicode                            # regenerate the Unicode tables in internal/
pixi run fuzz-bench guided all 1 30             # benchmark the fuzz loop (tools/fuzz_bench.mojo)
pixi run etna check                             # ETNA workloads: every witness fails with its mutant
pixi run etna run all all 5 10 1                # ETNA benchmark: WORKLOAD STRATEGY TRIALS BUDGET SEED (docs/etna.md)
pixi run etna shrink stlc bespoke 10 10 1        # shrunk sizes: integrated vs with_shrinker (docs/value-shrinking.md)
pixi run regressions                            # fixed bugs put back: each caught by its contracts (regressions/README.md)
pixi run format                                 # format / lint
pixi run book                                   # build the mdbook in book/build
pixi run book-test                              # compile and run the book's examples
```

## Workflow

- Load the `mojo-syntax` skill before writing or reviewing Mojo, together
  with this repository's `mojo-code-style` skill, and
  `mojo-docstring-style` for doc strings. The Modular skills are installed
  from `~/src/mojo/repos/skills` by symlinks in `~/.claude/skills/`;
  `git pull` there to update them. The style skills live in
  `.claude/skills/` and say how to refresh their copies of the guides.
- Prefer running a single test file over `pixi run test` while iterating;
  each file takes 30 s to 2 minutes to compile.
- Run `pixi run format` before considering a change done.
- When you need a Mojo API, check the stdlib sources and changelog listed in
  AGENTS.md rather than guessing; Mojo 1.3 differs from older Mojo.
