# From a sparse set of exceptional positions to a comparison

Let $b$ be in the specified power-of-two family and let $Q$ be the integer part of $\exp(100000001 b)$. The fixed guard fraction is $0 < \eta\le 1/20$. Put $k=10^6$. Sparsity means at most $\eta b/(32k)$ exceptional positions. The other masks are a common linear phase up to scalar phases. BridgeConclusion separates the phase and reduces the claim to a comparison on each square-length band. Every nonempty band is the full sample, by all_lengths.

## Choosing the cut

Let $g$ denote the guard length. The two powers have a common cut $w$ in the outer half of the guard, with the required sparsity on the two ends of both words. This follows from the one-sided maximal estimate in SparseCut. With $a=g-w$, the part of a word inside the new cut has lengths $a,m,a$ where $m$ is the original interior length. The outer digits that were cut off stay in the exponential sum as weights.

## Low and high frequencies

Use the Fourier expansion on the wider interval of digits. For an index $j$ modulo $D=b^{a+m+a}$ the height is the least $\max(q,|qj-Dz|)$ over integers $q>0,z$. The retained rational frequencies are reduced fractions with odd denominator at most $Q$. Multiplication by $b^a$ clears the power-of-two part of a denominator at most $Q$. GridRestore bounds the entrywise reconstruction error by
\[
(Q+1)^2(16Q/b^a+Q^2/b^m)\le Q^{-28}.
\]
The length estimates allow $b^a,b^m\ge Q^{40}$ for all sufficiently large $b$. InnerMass and TierMass sum the low-frequency errors in the two words.

At larger heights, partition the pairs of indices by the maximum height, with levels $X=Qb^i$. There are at most $b$ such levels. The total coefficient mass per level in the difference is at most
\[
5\bigl(b^8\exp(4\log(bX)/k)\bigr)^2.
\]
The estimate uses the sparse Fourier bounds extracted by scripts/spectrum.py. The normalized two-power Weyl estimate gives the factor $X^{-1/10000}$. TierPrice bounds the product by $\exp(-108b)$, leaving room for summation and the low-frequency error. The resulting bound is $\exp(-101b)|A_b|$ before the final conversion to the sparse comparison. SparseAll combines the size estimates, common cut, coefficient bounds and comparison for all sufficiently large bases.

The sparse estimate does not bound the contribution of masks with many exceptional positions. The two separate hypotheses left in TwoProducts apply to the original digit products.
