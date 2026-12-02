#!/usr/bin/env bash
# Single-thread rates of keymajor.c at bases 62, 60 and 58 (best shape found for each), and
# a 4-thread wall-clock run at base 62. Run nothing else on the machine meanwhile.
# Writes bench_<base>.log next to this script.
set -euo pipefail
cd "$(dirname "$0")"
gcc -O3 -march=native -fopenmp -Wall -Wno-unused-function -Wno-maybe-uninitialized keymajor.c -o keymajor
run() {  # base lo hi t k j : 3 seeds x 6 leaf-parent nodes x 12 keys, one thread
  local base=$1; shift
  for seed in 1 2 3; do OMP_NUM_THREADS=1 ./keymajor "$@" sample 6 $seed 12; done 2>&1 | tee -a bench_$base.log
}
rm -f bench_62.log bench_60.log bench_58.log bench_62_4t.log
run 62 62 3226266762397899821056 12769214149485414002625 9 9 4
run 60 60 556029612114824200908 2176782335999999999999 8 9 3
run 58 58 96720216587923470200 190292611382256487046 8 8 4
# whole leaf-parent nodes (all b keys each) on 1 and 4 threads: wall-clock throughput
OMP_NUM_THREADS=1 ./keymajor 62 3226266762397899821056 12769214149485414002625 9 9 4 sample 2 7 2>&1 | tee -a bench_62_4t.log
OMP_NUM_THREADS=4 ./keymajor 62 3226266762397899821056 12769214149485414002625 9 9 4 sample 8 7 2>&1 | tee -a bench_62_4t.log
