#!/usr/bin/env bash
# Correctness checks for keymajor.c. Writes verify.log next to this script.
# Brute force compares the join's survivor set and prefilter count with a big-integer
# predicate over every n of the range; the other modes compare the fast paths with exact
# reference code.
set -euo pipefail
cd "$(dirname "$0")"
gcc -O3 -march=native -fopenmp -Wall -Wno-unused-function -Wno-maybe-uninitialized keymajor.c -o keymajor
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
{
  echo "== brute force (survivor sets and prefilter counts), small bases"
  ./keymajor 28 52260814 91068707 5 4 2 brute
  ./keymajor 30 234613921 728999999 5 4 2 brute
  ./keymajor 32 1073741824 3408917801 6 5 2 brute
  ./keymajor 33 4142427847 7418918653 5 5 2 brute
  ./keymajor 34 9007680237 16212853071 5 5 2 brute
  ./keymajor 38 384662374829 386162374829 6 5 3 brute
  echo "== top certificates, one at a time (2,000,000 random P each, plus the range edges)"
  for a in "62 3226266762397899821056 12769214149485414002625 9 9 4" \
           "60 556029612114824200908 2176782335999999999999 8 9 3" \
           "58 96720216587923470200 190292611382256487046 8 8 4" \
           "38 384662374829 386162374829 6 5 3" \
           "34 9007680237 16212853071 5 5 2" \
           "32 1073741824 3408917801 6 5 2"; do
    ./keymajor $a certtest 2000000
  done
  echo "== vectorized tops of whole keys vs the reference certificate"
  ./keymajor 62 3226266762397899821056 12769214149485414002625 9 9 4 toptest 200
  ./keymajor 60 556029612114824200908 2176782335999999999999 8 9 3 toptest 300
  ./keymajor 58 96720216587923470200 190292611382256487046 8 8 4 toptest 300
  ./keymajor 58 96720216587923470200 190292611382256487046 9 8 3 toptest 100
  ./keymajor 38 384662374829 386162374829 6 5 3 toptest 300
  ./keymajor 32 1073741824 3408917801 6 5 2 toptest 300
  echo "== exact niceness check vs a plain digit loop, and 69 in base 10"
  ./keymajor 62 3226266762397899821056 12769214149485414002625 9 9 4 nicetest 1000000
  ./keymajor 60 556029612114824200908 2176782335999999999999 8 9 3 nicetest 1000000
  ./keymajor 58 96720216587923470200 190292611382256487046 8 8 4 nicetest 1000000
} 2>&1 | tee verify.log
