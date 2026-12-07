#!/bin/bash
# Run every proptest test file. Run from the repository root: pixi run test
# (or `pixi run test tests/test_engine.mojo` for one file).
#
# Files run in parallel, PROPTEST_JOBS at a time (default 2). Each file's
# output is printed in one piece when it finishes.
#
# Compiling a test file takes up to ~1.5 GB (7.6 GB before the engine
# erased the test function's type), so each file runs in its own
# systemd scope capped at PROPTEST_MEM_MAX (default 8G; "none" to turn the
# cap off) when `systemd-run --user` works: a file over the cap is killed
# and reported, instead of the OOM killer taking down the desktop. The
# worst case is PROPTEST_JOBS x PROPTEST_MEM_MAX; raise PROPTEST_JOBS only
# if that fits in free memory.
export PROPTEST_DATABASE=none
# The same settings on a CI server as here (no CI profile)
export PROPTEST_PROFILE=default
mem_max="${PROPTEST_MEM_MAX:-8G}"
capped=()
if [ "$mem_max" != none ] && systemd-run --user --scope -q true 2> /dev/null; then
    capped=(systemd-run --user --scope -q -p "MemoryMax=$mem_max" -p MemorySwapMax=1G)
fi

# mojo run FILE, under the cap; explain a kill
run_file() {  # file
    "${capped[@]}" mojo run -I . "$1"
    local status=$?
    if [ $status -eq 137 ] && [ ${#capped[@]} -gt 0 ]; then
        echo "KILLED: $1 (probably over PROPTEST_MEM_MAX=$mem_max)"
    fi
    return $status
}
files=("$@")
if [ ${#files[@]} -eq 0 ]; then
    files=(tests/test_*.mojo)
fi

# One file: run it directly, so its output streams as it goes
if [ ${#files[@]} -eq 1 ]; then
    echo "=== ${files[0]}"
    run_file "${files[0]}" || { echo "FAILED: ${files[0]}"; exit 1; }
    echo "All test files passed."
    exit 0
fi

jobs_max="${PROPTEST_JOBS:-2}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
start=$SECONDS

run_one() {  # index file
    local t0=$SECONDS
    run_file "$2" > "$out/$1.log" 2>&1
    echo $? > "$out/$1.status"
    echo $((SECONDS - t0)) > "$out/$1.time"
}

# Print a finished file's output, once
report() {  # index
    local i=$1 f=${files[$1]}
    echo "=== $f ($(cat "$out/$i.time")s)"
    cat "$out/$i.log"
    touch "$out/$i.reported"
}

report_finished() {
    local i  # not the launch loop's i
    for i in "${!files[@]}"; do
        if [ -f "$out/$i.time" ] && [ ! -f "$out/$i.reported" ]; then
            report "$i"
        fi
    done
}

for i in "${!files[@]}"; do
    while [ "$(jobs -rp | wc -l)" -ge "$jobs_max" ]; do
        wait -n
        report_finished
    done
    run_one "$i" "${files[$i]}" &
done
wait
report_finished

failed=()
for i in "${!files[@]}"; do
    [ "$(cat "$out/$i.status" 2> /dev/null)" = 0 ] || failed+=("${files[$i]}")
done
cap="uncapped"
[ ${#capped[@]} -gt 0 ] && cap="each capped at $mem_max"
echo "${#files[@]} files in $((SECONDS - start))s, $jobs_max at a time, $cap."
if [ ${#failed[@]} -gt 0 ]; then
    echo "FAILED: ${failed[*]}"
    exit 1
fi
echo "All test files passed."
