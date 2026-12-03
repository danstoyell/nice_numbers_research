#!/usr/bin/env bash
# A/B of the join variants on this GPU (base 62, shape (9, 9, 4)). Run from this folder after
# `cargo build --release`. Writes results/<host>-<date>-matrix/*.log and prints the RESULT lines.
# About 10 minutes on an Apple M4.
#
#   KMG_JOIN   join variant: planes (default; digit planes, 2k loads per word) or 4r5 / 4r6
#              (four-Russians tables of 5 or 6 digits per group, 13 or 11 loads per word)
#   KMG_TCAP   tops per pass of the planes join (multiple of 256, default 1024)
#   kb         keys per launch (argument after the seed; default 8, capped by buffer size)
set -euo pipefail
cd "$(dirname "$0")"
B=./target/release/key_major_gpu
out="results/$(hostname -s)-$(date +%Y%m%d-%H%M)-matrix"
mkdir -p "$out"
sysctl -n machdep.cpu.brand_string > "$out/machine.txt" 2>/dev/null || true
# exactness of every variant on two base-62 keys
for v in planes 4r5 4r6; do
  KMG_JOIN=$v $B verify-keys 62 9 9 4 4242424 0 31 2>&1 | tee "$out/verify_keys_$v.log" | tail -1
done
run() { # name, env..., then bench args
  local name=$1; shift
  env "$@" 2>&1 | tee "$out/bench_$name.log" | grep -E "RESULT|profile"
}
run planes_1024_kb8  KMG_JOIN=planes KMG_TCAP=1024 $B bench 62 9 9 4 12 62 1 8
run planes_2048_kb8  KMG_JOIN=planes KMG_TCAP=2048 $B bench 62 9 9 4 12 62 1 8
run planes_1024_kb16 KMG_JOIN=planes KMG_TCAP=1024 $B bench 62 9 9 4 12 62 1 16
run 4r5_kb8          KMG_JOIN=4r5 $B bench 62 9 9 4 12 62 1 8
run 4r6_kb8          KMG_JOIN=4r6 $B bench 62 9 9 4 12 62 1 8
run 4r6_kb16         KMG_JOIN=4r6 $B bench 62 9 9 4 12 62 1 16
# where the time goes, for each join variant
for v in planes 4r5 4r6; do
  run "profile_$v" KMG_PROFILE=1 KMG_JOIN=$v $B bench 62 9 9 4 3 62 2 8
done
echo "--- summary"
grep -h "RESULT\|profile" "$out"/bench_*.log
