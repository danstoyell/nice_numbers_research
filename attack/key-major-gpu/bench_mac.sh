#!/usr/bin/env bash
# The measurements for a Mac (Apple GPU, Metal). Run from this folder after `cargo build --release`.
# Writes results/<host>-<date>/*.log. Takes about 40-60 minutes, most of it the client's field.
set -euo pipefail
cd "$(dirname "$0")"
B=./target/release/key_major_gpu
out="results/$(hostname -s)-$(date +%Y%m%d-%H%M)"
mkdir -p "$out"
sysctl -n machdep.cpu.brand_string > "$out/machine.txt" 2>/dev/null || true
system_profiler SPDisplaysDataType 2>/dev/null | grep -E "Chipset|Cores|Metal" >> "$out/machine.txt" || true
# 1. exactness on this GPU
$B nicetest 2>&1 | tee "$out/nicetest.log"
./verify.sh > /dev/null 2>&1; cp verify.log "$out/verify.log"
grep -E "^verify:|nicetest:" "$out/verify.log"
# 2. two base-62 keys against a CPU join of the same keys (a few minutes of CPU each)
$B verify-keys 62 9 9 4 4242424 0 31 2>&1 | tee "$out/verify_keys_62.log"
# 3. key-major rate at base 62: a warm-up group, then 12 random groups of up to 62 keys
$B bench 62 9 9 4 12 62 1 2>&1 | tee "$out/bench_62.log"
# 3b. where the time goes: the same on 3 groups, each kernel synced and timed (slower overall)
KMG_PROFILE=1 $B bench 62 9 9 4 3 62 2 2>&1 | tee "$out/profile_62.log"
# 4. the client's own GPU path on this machine: one production-size base-62 field (1e17)
$B client 62 100000000000000000 1 1 2>&1 | tee "$out/client_62.log"
grep -h RESULT "$out"/*.log
