#!/usr/bin/env bash
# Exactness of the GPU kernels against brute force (src/reference.rs) on whole ranges of small
# bases, covering the edge cases of the base-62 shape (9, 9, 4): f0 up to 4, one- to three-digit
# keys, two to four cross digits. The sub-ranges were picked so that their top blocks pass their
# prefix certificates (elsewhere a sub-range's leading digits can repeat, leaving nothing to join).
# Then the check kernel on base 10 and 62. Writes verify.log.
set -euo pipefail
cd "$(dirname "$0")"
cargo build --release 2>&1 | tail -1
B=./target/release/key_major_gpu
{
  $B nicetest
  $B verify 28 52260824 91068683 5 4 2
  $B verify 30 234613950 728999999 5 4 2
  $B verify 40 3000000000000 3001000000000 6 4 3
  $B verify 42 31056267981702 31057267981702 6 5 4
  $B verify 44 146613270237163 146614270237163 5 6 3
  $B verify 45 248263345276197 248264345276197 5 5 4
  $B verify 45 426439581734268 426440581734268 6 6 3
} 2>&1 | tee verify.log
