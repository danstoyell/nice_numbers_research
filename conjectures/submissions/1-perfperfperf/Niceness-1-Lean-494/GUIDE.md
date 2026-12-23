# Why the last two labels can be recovered

This is a reading guide to the formal proof. The full argument is in the Lean sources. The theorem `Niceness.conjecture_one` at the end of `Joined.lean` proves the proposition in the author's unchanged `NicenessConjectures/Statements.lean`. The two declarations in `Exact.lean` check both the name and the expanded statement.

## Counts and multiplicities

Take \(b=2^k\) with \(k\ge3\) and \(4\nmid k\), and put \(m=b/2\). The digit word consists of the canonical base-\(b\) digits of \(n^2\) followed by those of \(n^3\), with no padding. Write \(A_b\) for the roots that have the required total length \(b\) and pass the digit-sum congruence. Write \(Q_j=Q(b,2,3,j)\).

Group the labels into pairs \((2i,2i+1)\). At level zero each label occurs exactly once. At level one, one pair \(i\) uses its even label twice and a distinct pair \(j\) uses its odd label twice. The other pairs use both labels once. If \(P_{ij}\) is the number of roots with this profile, the partition in `Levels.lean` gives

\[
 Q_1=\sum_{i\ne j}P_{ij}, \qquad \#\{(i,j):i\ne j\}=m(m-1).
\]

Making both copies of each repeated label distinguishable gives \(2!\,2!=4\) choices. The quantities to compare are \(Q_0\) and **\(4P_{ij}\)**. This is the test function in `Joint.lean`. Its common reference term is

\[
 M=|A_b|(b-1)b!/b^b.
\]

## Why coarse accuracy suffices

For each of those quantities \(Y\), the proof constructs a model sum \(S\) and a projected sum \(V\). For every sufficiently large permitted base, uniformly over all the profiles, the three inequalities proved are

\[
 |S-M|\le M/5,\qquad |V-S|\le S/5,\qquad |Y-V|\le M/5 .
\]

The first inequality controls the digits left at both ends of both words. The second controls the permutations of the remaining tokens after conditioning on each feasible assignment to the exterior. The last bounds the coefficient error from replacing the interior digits by a rational-frequency model. See `Joint.Bounds`, `Joint.finite_bounds` and `Joint.finite_conclusion` in `FiniteBound.lean`.

Combining the bounds gives \((4/5)^2-1/5=11/25\) and \((6/5)^2+1/5=41/25\). Thus

\[
 100P_{ij}\le 41M\le 44M\le 100Q_0 .
\]

This argument never divides by a count and covers \(M=0\). Summing over ordered pairs gives \(Q_1\le m(m-1)Q_0\). The fixed margins suffice for the conjecture. The theorem makes no claim that the normalized ratio converges to four.

## Where the analytic work enters

1. **Exterior and permutation estimates.** The `Low` modules prove the comparison for the actual exterior digits, including the modified inventories. The permutation estimates control the finite frequency sums after the exterior is fixed. Search for `eventual_exterior`, `mixing_exponential` and `all_but_coefficient`.
2. **Coefficient extraction.** The comparison of digit products is converted to a coefficient estimate by successive Cauchy estimates and finite approximations. The sparse case compares products with a common linear phase apart from exceptional positions. The far case handles masks separated from the character family. In the remaining case an expansion creates terms with many small uniformity norms. The relevant assembly points are `SparseWork.sparse_comparison`, `Core.actual_far`, `Circle.discrepancy_of_original`, `TwoProducts.lean` and `OneProduct.lean`.
3. **Uniformity on the original words.** Work on a band with a fixed square length. A positive density of designated positions with small Gowers norms of the required orders yields any fixed exponential saving, measured against \(|A_b|\). The proof chooses the orders, tolerances and cutoff with their prescribed dependencies. The digit-to-block step is `Carry.word_uniform`. The starting cubic estimate is `UpperLayout.upper_estimate`. The paired estimate `PairedLayout.paired` extends this to both powers.
4. **Expansion toward the endpoints.** In the last step the proof selects a target block, splits off the other blocks, and bounds the roots excluded by the simultaneous slope tests. It proves cancellation on the remaining progressions, restores the true digit products, and charges the boundary errors from shifts. The size of the permitted exceptional set is fixed before the desired saving. In `Joined.lean`, follow `Plan.choose`, `Pick.layout`, `Pick.keep`, `Pick.cancel`, `Pick.fixed`, `Pick.rows`, `Pick.weighted` and `StripLayout.strips`.
5. **Finite iteration.** The uncovered width parameter \(x\) changes to \((x+p)/2\), where \(p=(x/2+\min(x,1/2))/2\). This is at most \(7x/8\). At each fixed density \(\lambda>0\), finitely many steps leave fewer than \(\lambda b/2\) positions uncovered for all sufficiently large bases. This is enough to retain a positive density of designated positions. See `Strips.lean`, `ManyCover.lean`, `ManyLocalized.lean`, `TwoWindows.lean` and `OnlyStrips.lean`.

The result is an eventual inequality. It does not give a practical threshold, prove positivity from this inequality alone, or exhibit another nice number.
