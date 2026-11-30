# H4, typical coverage, a residue-family search, and base-32 near misses

Results received 2026-11-30 as a handoff, which is kept verbatim in
[nice_number_handoff.md](nice_number_handoff.md). The embedded programs are
extracted alongside it. The handoff contains the full proofs; this report
states the results and records how each claim was checked here.

## Verdict

**No second nice number, and no proof of uniqueness.** Four results:

1. **H4 is settled, negatively for prediction.** There is a distribution on
   legal digit words with zero chance of a pandigital outcome that still
   matches the uniform model on every symmetric digit-count statistic of
   degree below 2⌊(b−1)/5⌋, and on the full joint law of any fewer than
   ⌊(b−1)/5⌋ fixed positions.
2. **Typical coverage is a theorem.** For a uniformly random root of the
   right length, the share of labels occurring exactly j times across n² and
   n³ tends in probability to e^{−1}/j!. A typical root therefore covers
   1 − 1/e ≈ 63.21% of the alphabet. The result holds uniformly within each
   residue class mod b−1, so it survives the digit-sum sieve.
3. **A residue family is excluded in 19 bases.** These are roots whose square
   or cube is congruent mod b^L − 1 to a signed sum of at most two powers of
   b. All 49,351,472 such roots in 19 bases from 10 to 260 were checked.
   The only nice one is 69.
4. **Near misses do not repair downward automatically.** In base 32, the
   square-and-cube problem has exactly six pair-balanced roots: two at level
   3, three at level 4, one at level 6, and none at levels 1 or 2. Descent
   through every occupied level is therefore false as a statement about every
   base.

Together, results 1 and 2 say the following. Statistics of typical roots,
however exact, give no positive lower bound on the number of nice roots. Any
existence proof must use the arithmetic linking the two powers,
(n²)³ = (n³)², not only digit statistics.

## 1. H4: low-order statistics cannot force a hit

**Setting.**
- Fix b ≥ 6 and word lengths s + c = b.
- μ is uniform on pairs of words with nonzero first digits and the right
  digit sum mod b−1.
- Set g = ⌊(b−1)/5⌋.

**The construction.**
- Partition pairs into classes. A class records which positions hold labels
  from each group Gᵢ = {5i−4, …, 5i}, the sum of the digits in each group,
  and every other digit exactly.
- In a class that contains a pandigital pair, each group is an independent
  uniform choice among 381 assignments of five digits with the right sum.
  Exactly 120 of these are permutations.
- Reweighting by W = 1 − ∏ᵢ Zᵢ, with Zᵢ = (Iᵢ − p)/(1 − p) and p = 120/381,
  removes all pandigital mass.
- The reweighting preserves every function of fewer than g groups. Every
  symmetric polynomial of degree below 2g reduces to such functions, because
  the first power sum of the counts is constant.

**Consequence.** Matching moments, near-miss rates, or the joint law of a
few positions cannot by itself prove that a nice number exists. This answers
the question that [NEXT_HYPOTHESES](../NEXT_HYPOTHESES.md) listed as H4 and
left unattempted.

## 2. Typical coverage

**Theorem.** As b grows through bases with a length band, the fraction of
labels with exactly j occurrences in n² and n³ tends in probability to
e^{−1}/j!.

**Proof outline.**
- Fixed interior positions of both powers are jointly uniform up to
  O(b^{−A}). This follows from Weyl differencing, using the elementary
  exponential-sum bound for degrees 2 and 3 in the handoff's Appendix A.
- The joint factorial moments of the occurrence counts of any two labels then
  converge to those of independent Poisson(1) variables.
- So the fraction has the Poisson limit and vanishing variance.

**What it does not say.** The limiting law is silent about the exponentially
rare event of full coverage.

## 3. Residue-family search

**The family.**
- L is the root length. Require n² or n³ ≡ A·b^i + C·b^j (mod b^L − 1),
  with |A|, |C| ≤ b−1, plus the digit-sum sieve.
- Reduction mod b^L − 1 adds L-digit blocks. For example, n² = k(b^L − 1)
  makes the two blocks of the square digitwise complements of each other.

**The search.**
- The program solves the power congruences at each certified prime-power
  factor of b^L − 1 and recombines them by the Chinese remainder theorem.
- Per-base counts are in the handoff's section 3. The total is 34,231,507
  square-qualifying and 15,123,470 cube-qualifying roots, with 3,505 in
  both.
- This removes a structured family only. In small bases the family is
  essentially every root: in base 10, all 24 sieve-passing roots qualify.

## 4. Base-32 near-miss levels

**Definitions.**
- For even b = 2m, pair the labels as (0,1), (2,3), and so on.
- A root is pair-balanced when each pair supplies exactly two output digits.
- The digit-sum rule then forces exactly m odd digits. So as many pairs
  double their even label as double their odd label; call that number j.
  Exactly 2j labels are missing.

**Base-32 data.**
- The band is 2³⁰ ≤ n < 2^{95/3}, and the sieve leaves n ≡ 0 or −1
  (mod 31).
- The six pair-balanced roots are:

| Level j | Roots (decimal) |
|---:|---|
| 3 | 2,162,580,180 and 2,219,325,525 |
| 4 | 2,218,910,900, 2,262,143,935 and 3,194,400,270 |
| 6 | 3,207,705,221 |

## Verification here (2026-11-30)

Each item below was run in this repository's environment.

| Claim | Check | Result |
|---|---|---|
| H4 group count 381 and Z values 1, −40/87 | Direct enumeration of 5-tuples in {0,…,4} summing to 10 | Confirmed |
| H4 proof | Read line by line: within-class legality, independence, the degree reduction (P₁ = b constant, so fewer than g nonconstant factors) | No gap found |
| Six base-32 roots and their levels | `pair_counts.cpp`, and separately a short Python recomputation of every root's digits, pair counts, levels and sieve membership | Confirmed: levels 3, 3, 4, 4, 4, 6 |
| (Q₀, Q₁) for (n, n²) in bases 12, 14, 18, 20 | `pair_counts.cpp` | (0,9), (0,9), (9,127), (10,164) as stated; Q₀ agrees with [D1](../d1-quasi-nice/REPORT.md) |
| Modular search against brute force | `nice_number_search.py --self-test`, bases 8–20 | All nine bases agree; base 10 gives 24/24/24 and the hit 69 |
| Typical-coverage theorem | Read the outline; not re-derived | Standard Weyl-sum and moment argument; not independently checked |
| 19-base totals | Not rerun (long) | Taken from the handoff |

**Base-24 calibration.** For (n, n²) in base 24, the handoff asks whether the
pair-balanced roots missing exactly two labels number between 990 and 3,960,
around the fair-label prediction of 1,980.
- `pair_counts 24` scanned all 7,617,937,806 sieve-passing roots in a few
  minutes on one core.
- It found Q₀ = 60, agreeing with D1, and Q₁ = 2,040.
- The normalized ratio m(m−1)Q₀/(4Q₁) is 0.97, inside the conjectured window
  [½, 2] and close to the fair-label value 1.
- Output: [results/base24.txt](results/base24.txt).

## Files

| File | Contents |
|---|---|
| `nice_number_handoff.md` | The handoff as received: proofs, tables, appendices |
| `nice_number_search.py` | Residue-family search with certified factorizations. Needs SymPy; run `--self-test` |
| `pair_counts.cpp` | Base-32 enumerator and (Q₀, Q₁) control counter. Build with `g++ -std=c++20 -O3`; arguments `24`, `26` or `30` run the larger controls |
| `results/` | Outputs of the runs made here |
