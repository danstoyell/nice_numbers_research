# Cancellation from the middle of the cube

## What is proved

Let $L=\lfloor(b+3)/5\rfloor$ and let $s$ be the number of digits in the square. The region in Core.middle consists of positions
\[
s+L+i,\qquad L\le 100i\le 99L
\]
in the concatenated word, numbered from zero. The remaining square and cube masks can be arbitrary functions of modulus at most one.

* Core.actual_far gives some fixed positive exponential saving for any common mask at fixed positive normalized distance from every real-frequency character times a unit complex scalar. At most $b/100$ positions may use different masks.
* Core.prior gives any prescribed fixed exponential saving if a positive fraction of all positions are in this region and their masks are sufficiently small in all the specified Gowers norms. The order bound is $10^{13}$, and the threshold and minimum base may depend on the density and requested saving.

These assertions hold on each legal square-length band, normalized by the size of the entire eligible root set.

## Four-window estimate

The input is Zeolite's general inequality denseAH. The preparation script uses the specified revision of Nice3-proof, changes the namespace and module names to avoid conflicts, and discards print commands. The resulting proof uses the general inequality before the specialization to centered digit sets in the earlier work.

MiddleGate and MiddleEnergy identify the two cyclic models used in the derivations. The real part of the normalized additive cube in the four-window estimate is the $2^s$-th power of the corresponding Gowers norm, with $s$ here denoting the order of that norm. The two starting vertices have the same sign convention. This comparison is exact for the least-significant-digit-first packet.

For any active order the carry estimates bound that norm by $q^{h-2}$ when $h$ positions qualify. In the small-norm case we have the stronger $q^h$. A finite induction covers all required orders. For far masks $q<1$ is fixed by the distance. For small masks we can choose any $0<q<1$ before fixing the threshold.

## Choosing the constants

Choose an auxiliary integer $M$ above the fixed lower bound needed to absorb the constants in the window estimate. It is held fixed as the true base $b$ increases. Group $e$ designated digits so that
\[
(q^e)^{40} M\le 1.
\]
For the far case choose $e$ after $M$ and $q$. In the small-norm case take $e=1$ and $q=1/M$.

Suppose $H$ positions qualify and $L\le cH$. Set $v=\lfloor H/(2e)\rfloor$. For sufficiently large $L$ we have $L\le 4ce\,v$. The block selected by the four-window argument contains at least $H/10^{11}$ qualifying positions. After reserving two positions it still supplies $\lfloor v/10^{11}\rfloor$ groups. MiddleBudget proves these bounds with the integer roundings.

Use the allowance and constant estimates with auxiliary base $M$ and density parameter $4ce$. This produces a divisor $D$ depending on $c,e$ and the fixed order bound. MiddleEstimate absorbs the leading-word cuts and proves an upper bound of
\[
 b^L M^{-(\lfloor L/D\rfloor-1)}
\]
before the congruence restriction, uniformly in the real linear twist. The congruence costs at most a factor $b$, and the lower bound on the number of eligible roots costs another $b^2$. MiddleRate absorbs both losses for every positive $x$ satisfying $20Dx\le \log M$.

For far masks such an $x$ always exists. When the target rate is prescribed first, $D$ is independent of $M$ because $e=1$. We choose $M$ sufficiently large and only then choose the digit threshold.

## Remaining statement

OneProduct splits the designated positions into this region and its complement. At least half the designated positions lie on one side. This proves the implication from Remaining to the exact conjecture. Remaining is an unproved statement about the complementary positions. Its quantifiers, together with those in Many.Local, appear in verification.log.
