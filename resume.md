# Resume: proptest / decl_fuzz work (written 2026-11-30)

Read this to pick up where the previous session (on the user's desktop)
left off. Also read `CLAUDE.md`/`AGENTS.md` (loaded automatically), and
for decl_fuzz, `docs/featherweight-mojo.md`, the design notes; its last
sections are the most recent work.

## Before anything else: the user's standing rules

These were stored in Claude's memory on the other machine, which this
machine doesn't have.
- **Commits:** the user commits by hand; never commit or push yourself.
  After every change, overwrite (never append) `commit_msg.txt` in the
  repo root with one short line (under 20 words) describing all
  uncommitted work (check `git log -1` first), and say you did. No
  Co-Authored-By or any other attribution line, anywhere.
- **Mojo bugs:** don't file issues or comment on modular/modular. A Mojo
  team member said they're not interested in fuzzer-found violations,
  only practical bugs. Record each new bug in
  `mojo-bugs/unfiled/<short-name>/` (`README.md` + `repro.mojo`; the
  layout is in `mojo-bugs/README.md`) and tell the user. Rechecking
  filed issues on new nightlies (read-only) is fine.
- **Memory safety:** a run once OOM-killed the user's desktop. Run
  anything heavy inside
  `systemd-run --user --scope -q -p MemoryMax=XG -p MemorySwapMax=1G ...`,
  keep the total under 16 GB unless the user raises it for this machine
  (check `free -g` and `nproc` first), and say what the expected peak
  is before starting a big run.
  - `pixi run test` is now safe by default: 2 files at a time, each in
    an 8 GB scope.
  - One decl_fuzz worker uses about 410 MB, plus about 150 MB per
    generated-program build. 4 workers stay under 3 GB; 8 workers peak
    around 7 GB.
  - Building decl_fuzz itself takes 1.5 GB and 30 s.
- **Spelling:** American everywhere (color, labeled, memoize). Quote
  Hypothesis's British names verbatim.
- **Mojo version:** 1.3 only (pinned nightly 1.3.0.dev2026113005 in
  `pixi.toml`); no 1.2 backports.
- **Killing processes:** never `pkill -f`/`pgrep -f` with a pattern
  from your own command line: it kills your own shell. Use
  `ps -eo pid,args | grep "[p]attern"`, then kill PIDs.

## Current state

- **`master`:** f0e9226 (test_strategies split; run_all.sh safe
  defaults).
- **Uncommitted when this was written, probably committed by now (check
  `git log`):** the decl_fuzz "More of Optional, part 1" step, in
  `examples/decl_fuzz/decl_fuzz.mojo` and `docs/featherweight-mojo.md`.
  `commit_msg.txt` held its message. Also the untracked
  `mojo-bugs/unfiled/ext-refined-cond/`.
- **That step added:**
  - `(o.value() if o else d)` and `(o.take() if o else d)` (E_OGET,
    R_OGET).
  - `==`/`!=` of `Optional[Int]` (E_OEQ, R_OEQ).
  - Implicit Optional conversions in `return`, assignment and typed
    `var`.
  - `.Some(ref bN)` on Optional variables.
  - Mutants `opt_copy`, `opt_take`, `opt_eq` (MU 68-70).
  - Stats `opt_value`, `opt_take`, `opt_eq`.
- **Fixed during validation:**
  - `dead_hidden`: skip refined conditional variables in branches Mojo
    checks as dead (#7770).
  - The ext-refined-cond workaround (`DECL_FUZZ_NO_EXT_COND_WORKAROUND`).
- **Validated on 1130:** the final round (seeds 13031-13035) was all
  OK: 600 stage 2 programs, 700 mutants and 700 near misses.
- **Earlier in the same session:**
  - The engine bounds its DataTree (500k nodes) and result cache (500k
    choices). That was the cause of the OOM.
  - Pinned 1130.
  - Removed workarounds for #7781, #7829, #7830 and #7710.
  - The book check (`pixi run book-test`) passes 86/86, and the full
    test suite passes.

## How to run decl_fuzz

From the repo root (`pixi install` first on a new machine):

```sh
mkdir -p build
systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=1G \
    pixi run mojo build -I . examples/decl_fuzz/decl_fuzz.mojo -o build/decl_fuzz
```

Generation only (fast, no compiler; checks the generator and evaluator):
a stub oracle as the second argument.

```sh
printf '#!/bin/bash\necho OK\n' > build/ok.sh; chmod +x build/ok.sh
PROPTEST_DATABASE=none PROPTEST_WORKERS=4 PROPTEST_SEED=1 PROPTEST_MAX_EXAMPLES=300 \
  DECL_FUZZ_STATS=1 DECL_FUZZ_NO_SHRINK=1 DECL_FUZZ_LOG=build/gen.log \
  build/decl_fuzz build/w build/ok.sh > build/gen.out
```

`DECL_FUZZ_STATS=1` prints a `stats ...` line per program; sum them to
see what was reached. With mutants it prints `mutant|unmutated <kind>
chances=N`. To count forms in the program text, give a stub oracle that
copies `$1/program.mojo` somewhere and echoes OK.

A validation campaign has to run **inside the pixi env**: `pixi run bash
validate.sh`. Otherwise `mojo` isn't on PATH and every case is BUILD_FAIL.
A script like the one used:

```bash
#!/bin/bash
cd /path/to/proptest
export MOJO=mojo PROPTEST_DATABASE=none PROPTEST_WORKERS=4
V=$PWD/build/val; mkdir -p $V
cap() { systemd-run --user --scope -q -p MemoryMax=6G -p MemorySwapMax=0 "$@"; }
dfrun() {  # name seed n [VAR=val]
  local name=$1 seed=$2 n=$3; shift 3
  rm -rf $V/$name $V/$name.bad $V/$name.known $V/work_$name
  cap env "$@" DECL_FUZZ_STATS=1 DECL_FUZZ_LOG=$V/$name PROPTEST_SEED=$seed \
    PROPTEST_MAX_EXAMPLES=$n DECL_FUZZ_NO_SHRINK=1 build/decl_fuzz $V/work_$name > $V/$name.log 2>&1
  echo "== $name $(date +%H:%M) exit $?: $(sort $V/$name 2>/dev/null | cut -d' ' -f1 | uniq -c | sort -rn | tr '\n' ' ')" >> $V/summary.txt
}
dfrun stage2 14001 600
dfrun mu 14002 400 DECL_FUZZ_MUTANTS=1
dfrun mu_t 14003 300 DECL_FUZZ_MUTANTS=opt_take,opt_copy,opt_eq,opt_implicit
dfrun near 14004 400 DECL_FUZZ_NEAR=1
dfrun near_t 14005 300 DECL_FUZZ_NEAR=opt_implicit,ref_payload
echo DONE >> $V/summary.txt
```

Each case that isn't OK is kept in `$V/<name>.bad/<id>/` (`program.mojo`,
`verdict.txt`, `build_o0.txt`, ...). Cases often appear twice (same
worker): count distinct programs. Seeds 13001-13035 are used; start at
14001.

Triage habit: decide whether a failure is the generator's (fix it) or
Mojo's (minimize it to a standalone repro, check it on an older nightly
if one is around, record it in `mojo-bugs/unfiled/`, add a workaround
gated by a `DECL_FUZZ_NO_..._WORKAROUND` env var). Before adding a new
form, probe Mojo's behavior with small programs (valid and invalid
variants, to get the exact error messages for mutants). Then document
the step in `docs/featherweight-mojo.md`: probes, what FM generates, a
kinds table, validation numbers. Run `pixi run format` before finishing.

## Next steps

1. **Rest of "More of Optional"** (the "Beyond the paths" list at the
   end of `docs/featherweight-mojo.md`):
   - Optional fields of structs. The evaluator, capabilities and
     patterns on fields all need them.
   - Payloads that are only Movable.
   - `value()`/`take()` where the context knows the value is there
     (after `if o:`, in a `.Some` case) instead of behind a ternary.
   - `==` with `None` and of enums.
   - `.Some(ref x)` on fields.
   - `opt_take` mutants are the rarest; more chances would help.
2. **Other generator features**, also from "Beyond the paths":
   - "More of lists": indexing, lists as fields, `if case`/`guard` on
     lists.
   - "More ownership": union-origin `ref` bindings and methods, which
     the #7781 fix (in 1130) unblocks; probe them first.
   - "More conditional types": conditional results bound to locals and
     refined, unblocked by the #7830 fix.
3. **Recheck on new nightlies:**
   - The open issues (#7840-#7844, #7836, #7711, #7760, #7783, #7759,
     #7785, #7811-#7820, #7828, #7835, #7838).
   - The `mojo-bugs/unfiled/` repros.
   - Remove workarounds as fixes land.
   - To try a newer nightly without touching the project, use a scratch
     pixi env with `mojo = "==1.3.0.devYYYYMMDD05"`, and point the
     fuzzers at it with `MOJO=...`.
4. **Fork-mode slowdown (optional):** under `mojo run`, forked test
   cases seemed slower on 1130 than on 1117. Compare the same built
   binary on both if it matters.
5. **Community package:** the modular-community submission waits for
   Mojo 1.3.0 stable; the checklist is in `docs/community-edition.md`.

## Optional: carry over the full memory

The previous session's memory files are on the desktop in
`~/.claude/projects/-home-bpr-src-mojo-proptest/memory/`. The longest,
`decl-fuzz.md`, logs every decl_fuzz step, bug and workaround. If the
user copies that directory to the same place under this machine's
project path, Claude loads it automatically.
