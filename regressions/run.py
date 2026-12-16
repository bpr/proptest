#!/usr/bin/env python3
"""Put fixed bugs back in and check that the tests catch them (regressions/README.md).

    pixi run regressions                  every entry: the clean tree passes, each injection is caught
    pixi run regressions ID ...           only these entries
    pixi run regressions --matrix         also run every entry's tests against every injection
    pixi run regressions --check          only check that every injection applies and reverses

`proptest/` and `tests/` are copied to a scratch directory (one copy for the
clean tree, one per entry), so the working tree is never touched and
uncommitted changes are tested as they are. Test files are built with
`mojo build`, JOBS at a time (default PROPTEST_JOBS, else 2), each in a
systemd scope capped at MEM_MAX (default PROPTEST_MEM_MAX, else 8G) when
`systemd-run --user` works, as tests/run_all.sh does.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
HERE = ROOT / "regressions"
COPY = ["proptest", "tests"]
# A test that fails, dies, or runs past the time limit did not pass.
CAUGHT = ("fail", "crashed", "timed out")
RESULT = re.compile(r"^\s*(pass|fail|skip)\w*\s*\[[^\]]*\]\s*(\S+)", re.I | re.M)
ANSI = re.compile(r"\x1b\[[0-9;]*m")
FIELDS = ("id", "title", "class", "symptom", "cause", "found_by", "fixed_in", "oracles", "regression")


def entries(ids):
    found = sorted(p.parent for p in HERE.glob("*/meta.json"))
    if ids:
        missing = set(ids) - {p.name for p in found}
        if missing:
            sys.exit(f"no such entries: {', '.join(sorted(missing))}")
        found = [p for p in found if p.name in ids]
    out = []
    for d in found:
        meta = json.loads((d / "meta.json").read_text())
        if meta.get("id") != d.name:
            sys.exit(f"{d.name}/meta.json: id is {meta.get('id')!r}")
        absent = [f for f in FIELDS if f not in meta]
        if absent:
            sys.exit(f"{d.name}/meta.json: no {', '.join(absent)}")
        if not meta["oracles"]:
            sys.exit(f"{d.name}/meta.json: no oracles (the contracts that must catch it)")
        if not (d / "injection.patch").exists():
            sys.exit(f"{d.name}: no injection.patch")
        meta["dir"] = d
        out.append(meta)
    return out


def tests_of(meta, kinds=("oracles", "regression")):
    for kind in kinds:
        for t in meta.get(kind, []):
            yield kind, t


def label(t):
    return f"{t['file']}::{t['name']}"


def copy_tree(dest):
    dest.mkdir(parents=True)
    for name in COPY:
        shutil.copytree(ROOT / name, dest / name, ignore=shutil.ignore_patterns("__pycache__", ".proptest"))


def git_apply(tree, patch, *flags):
    return subprocess.run(["git", "apply", *flags, str(patch)], cwd=tree, capture_output=True, text=True)


def touched(patch):
    return sorted(set(re.findall(r"^\+\+\+ b/(\S+)", patch.read_text(), re.M)))


def digest(tree, files):
    h = hashlib.sha256()
    for f in sorted(files):
        p = tree / f
        h.update(f.encode() + b"\0" + (p.read_bytes() if p.exists() else b"<missing>"))
    return h.hexdigest()


class Builder:
    """Builds and runs test files, under a memory cap when it can."""

    def __init__(self, mem_max, timeout, log):
        self.capped = []
        if mem_max != "none" and shutil.which("systemd-run"):
            probe = subprocess.run(["systemd-run", "--user", "--scope", "-q", "true"], capture_output=True)
            if probe.returncode == 0:
                self.capped = ["systemd-run", "--user", "--scope", "-q",
                               "-p", f"MemoryMax={mem_max}", "-p", "MemorySwapMax=1G"]
        self.timeout = timeout
        self.log = log
        self.env = dict(os.environ, PROPTEST_DATABASE="none", PROPTEST_PROFILE="default")

    def write(self, header, text):
        self.log.write(f"\n===== {header}\n{text}")
        self.log.flush()

    def run_file(self, tree, file, names, tag):
        """Build `file` in `tree` and run the tests `names`.
        Returns ({name: "pass" | "fail" | "crashed" | "timed out" | "missing" | "build failed"}, built)."""
        binary = tree / "build" / pathlib.Path(file).stem
        binary.parent.mkdir(exist_ok=True)
        build = subprocess.run([*self.capped, "mojo", "build", "-I", str(tree), "-o", str(binary), str(tree / file)],
                               cwd=tree, env=self.env, capture_output=True, text=True)
        if build.returncode != 0:
            self.write(f"{tag}: build {file}", build.stdout + build.stderr)
            return {n: "build failed" for n in names}, False
        seen, status = self.run(binary, tree, names, f"{tag}: {file}")
        if status != 0:
            # The binary died, or a test hung: run the rest one at a time, so
            # each gets its own verdict.
            for n in [n for n in names if n not in seen]:
                alone, st = self.run(binary, tree, [n], f"{tag}: {file} {n}")
                seen[n] = alone.get(n) or ("timed out" if st is None else "crashed" if st != 0 else "missing")
        return {n: seen.get(n, "missing") for n in names}, True

    def run(self, binary, tree, names, header):
        try:
            r = subprocess.run([str(binary), "--only", *names], cwd=tree, env=self.env,
                               capture_output=True, text=True, timeout=self.timeout)
        except subprocess.TimeoutExpired as e:
            out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
            self.write(header, out + f"\n(timed out after {self.timeout} s)\n")
            return {}, None
        out = ANSI.sub("", r.stdout + r.stderr)
        self.write(header, out)
        seen = {}
        for verdict, name in RESULT.findall(out):
            if name in names:
                seen[name] = verdict.lower()
        return seen, r.returncode


def run_tests(builder, tree, tests, tag, pool):
    """Run `tests` (dicts with file and name) in `tree`, one build per file.
    Returns futures of ({label: verdict}, built)."""
    by_file = {}
    for t in tests:
        by_file.setdefault(t["file"], set()).add(t["name"])

    def one(file, names):
        res, built = builder.run_file(tree, file, sorted(names), tag)
        return {f"{file}::{n}": v for n, v in res.items()}, built

    return [pool.submit(one, f, n) for f, n in by_file.items()]


def gather(futures):
    results, built = {}, True
    for f in futures:
        r, b = f.result()
        results.update(r)
        built = built and b
    return results, built


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--matrix", action="store_true", help="run every entry's tests against every injection")
    ap.add_argument("--check", action="store_true", help="only check that every injection applies and reverses")
    ap.add_argument("--json", help="also write the results to this file")
    ap.add_argument("--keep", action="store_true", help="keep the scratch copies and the log")
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("PROPTEST_JOBS", "2")))
    ap.add_argument("--mem-max", default=os.environ.get("PROPTEST_MEM_MAX", "8G"))
    ap.add_argument("--timeout", type=float, default=600, help="seconds a test binary may run")
    args = ap.parse_args()
    sys.stdout.reconfigure(line_buffering=True)  # progress shows in a log as it goes
    if not args.check and not shutil.which("mojo"):
        sys.exit("mojo is not on PATH: run this with `pixi run regressions`")
    metas = entries(args.ids)
    scratch = pathlib.Path(tempfile.mkdtemp(prefix="proptest-regressions-"))
    clean_tree = scratch / "clean"
    copy_tree(clean_tree)
    log = open(scratch / "log.txt", "w")
    problems, report = [], {"entries": {}, "clean": {}}

    # 1. Every injection applies to the tree as it is, reverses back to it
    # byte for byte, and touches only the library.
    for m in metas:
        patch = m["dir"] / "injection.patch"
        files = touched(patch)
        m["applies"] = False
        outside = [f for f in files if not f.startswith("proptest/")]
        if outside:
            problems.append(f"{m['id']}: injection.patch touches files outside proptest/: {outside}")
            continue
        before = digest(clean_tree, files)
        r = git_apply(clean_tree, patch)
        if r.returncode != 0:
            problems.append(f"{m['id']}: injection.patch does not apply: {r.stderr.strip()}")
            continue
        changed = digest(clean_tree, files) != before
        r = git_apply(clean_tree, patch, "-R")
        if r.returncode != 0 or digest(clean_tree, files) != before:
            problems.append(f"{m['id']}: injection.patch does not reverse cleanly")
            continue
        if not changed:
            problems.append(f"{m['id']}: injection.patch changes nothing")
            continue
        m["applies"] = True
    print(f"{sum(m['applies'] for m in metas)}/{len(metas)} injections apply and reverse")
    if args.check:
        return finish(problems, report, args, scratch, log)

    every = {label(t): t for m in metas for _, t in tests_of(m)}
    builder = Builder(args.mem_max, args.timeout, log)
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        # 2. On the clean tree every test passes.
        t0 = time.time()
        clean, _ = gather(run_tests(builder, clean_tree, every.values(), "clean", pool))
        report["clean"] = clean
        bad = {n: r for n, r in clean.items() if r != "pass"}
        print(f"clean tree: {len(clean) - len(bad)}/{len(clean)} tests pass ({time.time() - t0:.0f}s)")
        for n, r in bad.items():
            problems.append(f"clean tree: {n} is {r}")

        # 3. With an entry's injection, each of its tests fails: the
        # oracles, which test the bug's class, and the regression tests,
        # which pin the reported case. Each entry gets its own copy.
        t0 = time.time()
        pending = []
        for m in metas:
            if not m["applies"]:
                continue
            tree = scratch / m["id"]
            copy_tree(tree)
            git_apply(tree, m["dir"] / "injection.patch")
            chosen = every.values() if args.matrix else [t for _, t in tests_of(m)]
            pending.append((m, run_tests(builder, tree, chosen, m["id"], pool)))
        for m, futures in pending:
            res, built = gather(futures)
            own = [label(t) for _, t in tests_of(m)]
            caught = sorted(n for n, r in res.items() if r in CAUGHT)
            missed = [n for n in own if res.get(n) not in CAUGHT]
            report["entries"][m["id"]] = {"results": res, "caught_by": caught, "built": built}
            status = "CAUGHT" if not missed else ("BUILD FAILED" if not built else "MISSED")
            print(f"{m['id']}: {status}; failing: {', '.join(short(n) for n in caught) or 'none'}")
            for n in missed:
                problems.append(f"{m['id']}: {n} is {res.get(n)} with the injection (must fail)")
        print(f"injections: {time.time() - t0:.0f}s")
    return finish(problems, report, args, scratch, log)


def short(name):
    return name.split("::")[-1]


def finish(problems, report, args, scratch, log):
    log.close()
    report["problems"] = problems
    if args.json:
        pathlib.Path(args.json).write_text(json.dumps(report, indent=1) + "\n")
    if args.matrix and report["entries"]:
        print("\nmatrix (X: fails with the injection)")
        for eid, e in report["entries"].items():
            print(f"  {eid}")
            for n in sorted(e["results"]):
                if e["results"][n] in CAUGHT:
                    print(f"    X {short(n)}")
    for p in problems:
        print("PROBLEM:", p)
    if args.keep or problems:
        print(f"scratch copies and log: {scratch}")
    else:
        shutil.rmtree(scratch)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
