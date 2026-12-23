# Structured factors and the regional induction

## Removing the structured factors

The polynomial clipping argument in `Dual` and `Energy` gives an iteration with a fixed polynomial and bounded step count. The lemma `Many.split` in `ManyApprox.lean` tracks its absolute coefficient cost. The decomposition is $v=w+2g$ with $w$ and $g$ bounded by one, all required uniformity norms of $g$ at most the specified threshold, and a cost bound $C$ for $w$ independent of the digit group. Cost is closed under addition, multiplication and conjugation with the usual bounds.

Each dual function of order $j$ admits $j$ rows. Splitting the first direction produces a full conjugated cube on the other directions translated by that direction, times the cube with its base vertex omitted. Padding by constant rows attains the same row count $r$ for all orders $j\le r$. In `ManyGroup`, the auxiliary variables are regrouped by row using an explicit equivalence of finite probability spaces. The auxiliary coordinates run over all individual occurrences, including repeated factors of products. Their number never enters the depth.

For $X$ structured inputs with real polynomials $P_i$ of degree at most three, suppose their fractional parts on the retained common support lie in coordinate intervals of length $2^{-D-3}$, where $D$ is `Depth.totalDirections r`. The theorem `Many.structured_test` in `ManyEndpoint.lean` bounds the $2^D$ power of the absolute mean by
$$
 (C^{|X|})^{2^D}\left(\mathbb E_u |\mathbb E_z \Delta_u F(z)| + c_D\,4M/R\right).
$$
Here $F$ includes every cutoff, $u$ consists of $D$ independent pairs drawn using the chosen uniform seeds in $[-M,M]$, and $4M\le R$. The finite error constants are $c_0=0$ and $c_{k+1}=c_k+4^{2^k}$. In particular the conditioning on the auxiliary variables is absent from the last average.

## Removing scalar factors and linear windows

For a scalar factor with a finite expansion into polynomial phases of degree at most three and coefficient mass at most $B\ge 1$, four further directions suffice. Differencing squares its coefficient bound, which balances the square root in the removal estimate. This holds with the same laws used for the first $D$ directions. A finite partition is available for rational polynomial inputs. On a grid of size $M$ divide the circle into $a$ equal half-open bins. For each ordered pair of bins $i,j$, assign $x$ the probability over uniform grid points $y$ that $y+x$ lies in $i$ and $y$ lies in $j$. These $a^2$ functions are nonnegative and sum to one. When $i\ne j$, the fractional part of $x$ lies in a fixed interval of length $2/a$ on the support. The diagonal choices require distance less than $1/a$ to an integer. The Fourier expansion is finite, and Parseval bounds its absolute coefficient sum by one via the two bin indicators. Multiplying the functions over all inputs preserves this bound. Discarding all choices with at least $K$ diagonal occurrences costs at most the indicator of at least $K$ inputs near integers. This avoids a cutoff approximation limit for rational grids.

The estimate `Many.exceptional_roots` supplies the needed tail bound on the actual sieve. Take $H$ fixed and large, choose $a\ge16H$, and majorize each near-integer event by $4H^{-2}|\sum_{d<H}e(dx)|^2$. For a fixed $K$-element subset of positions, finite multiplication of these sums produces $H^K$ diagonal terms. Each off-diagonal frequency has numerator equal to a difference of two distinct base-$b$ words. Discarding $r$ positions at each end forces every numerator to be a multiple of $b^r$ and its absolute value to be at most $KHb^{m-r}$, where $m=jL$. This rules out all small height witnesses for $X=\exp(4000Hb)$ when $r$ is a positive multiple of $b$ and $b$ is sufficiently large. The polynomial average estimate gives a saving $X^{-1/1000}$. It absorbs the off-diagonal terms in each moment. The remaining $2^{m+1}(4/H)^K$ reaches any fixed exponential rate by increasing $H$. We take $K=r=\lceil \nu b/12\rceil$ for threshold $\nu b$ in the two words together, and pay the factor $b^2$ for normalization on the sieve.

The lemma `Many.retain_band` uses this tail bound prior to estimating the individual retained sums. The latter require only a fixed larger rate since there are at most $(a^2)^b$ choices. In `ManyLocalized`, `LocalizedStep` suffices at all paired and successive stages. For every retained sum the scalar coefficient bound holds on every arithmetic progression. The simultaneous support condition passes to any number of copies with arbitrary base points and steps by `Localized.window`.

The linear windows are then removed with the finite iteration in `AuxIteration`. Their fees enter after lifting to $D+4$ differences. The term still requiring a distribution estimate compares the signed average in the final variable with the modulus of the corresponding differenced target packet, averaged over all the shift pairs. This term can be estimated after integrating the outer parameters.

## Induction on the legal bands

The theorem `Many.covered_next` in `ManyRegion.lean` expands only the binary choices on the prior region. A branch with enough remainders is estimated on the original root average. All other branches have bounded-cost structured masks in the prior region, except for a fixed sparse set. The binary coefficient sum is $3^b$, absorbed by requesting rate $B+2$. The new order and sparse allowance are fixed before choosing the prior threshold. The latter fixes $C$, and then the new digit threshold is chosen.

`ManyCover` implements the induction from the upper cube through the paired region and all successive strips. The count of the remaining extreme positions uses the canonical square and cube lengths. `ManyWindows` reduces the local hypotheses to packet estimates with no further small-norm thresholds.

The regional induction takes the window estimates as separate inputs. Their arithmetic ingredients include the decompositions into progressions and the integrated separation estimates below.

## Quantitative extrapolation on the remaining sparse phases

The theorem `Many.extrapolate` needs a set of at least $L/K$ hits in $[0,L)$, with $K\ge100$, $L\ge K^{60}$ and error $\epsilon K^{60}\le1$. For a real quadratic $a n^2+c n+d$, one multiplier $1\le q\le K^{60}$ gives the bounds
$$
 \|q a\|\le K^{60}\epsilon/L^2,\qquad
 \|q c\|\le K^{60}\epsilon/L,\qquad
 \|q d\|\le K^{60}\epsilon.
$$
Here the norms denote distance to the integers. A direct proof uses many pairs of hits at the same difference $h$. The difference polynomial is linear with slope $2ah$, so linear recurrence applies. Pigeonhole its multiplier over $h$ and apply linear recurrence a second time to recover $a$. This makes the original quadratic term small modulo one after multiplying. One more linear recurrence recovers $c$ and evaluation at a hit recovers $d$.

For arbitrary real cubic phases with mean of modulus at least $1/K$ on $[0,R)$ and $R\ge K^{302}$, `Many.cubic_inverse` detects the linear coefficient up to $K^{302}/R$ with a multiplier at most $K^{302}$. The proof uses the quadratic inverse estimate on differences to detect both nonlinear terms simultaneously. They can then be frozen along a progression whose step is the common denominator.

In `ManyRoute`, a list of centered draws may have arbitrary integer step vectors, including steps depending on the outer root. Each draw is uniform on a subset of an interval $[0,L)$ of density at least $1/K$. Success on a weighted average gives many successful fibers. After eliminating the later variables at zero, one pigeonholes the resulting multipliers and applies quadratic extrapolation on the current coordinate. The powers of $K$ needed by this recursion are explicit. The total loss exponent `charge n` includes the $2n$ independent draws of $n$ shift pairs and the final extraction in $x$. It depends only on the number of directions. In particular, these arguments never require a joint lower bound for the density of shifts after subsetting.

The integrated bounds `Many.mode_bound` and `Many.paired_mode` work on arbitrary retained $x$-sets. For the paired case the second target slope has already been assigned to the nuisance windows. The normalized bound is $1/K$. For fixed displacements $u_i$ and cubic frequencies $C_i$, the two possible perturbations of the target frequency are $3\sum C_i u_i$ for squares and $\sum C_i$ for cubes. This is why one can hold the two preliminary differences fixed throughout the $x$ average. `Many.paired_particle` feeds this estimate into the finite Fourier expansion of the smoothed sparse factors.


## Integer scales for the sparse estimate

Let $V=b^t$ denote the target width. In the preceding extrapolation estimates take $K=V^{32}$. At a fixed bound on the number $n$ of directions, set $R=b^{9000u}$ and require $32t\,\mathrm{charge}(n)\le u$. The available progression length $V b^u$ then dominates $K^{\mathrm{charge}(n)}$. The density guaranteed by the alignment parameter $\tau\ge1/V$ is at least $1/K$. The finite Fourier expansion of each sparse copy costs at most $1280b(b^3+1)$. The bound $10\cdot 2^n \# I\le t$ therefore makes the product of all these costs at most $V$. For Section 8 the four corners are already included in $I$. In both settings the smoothing transfer costs at most $V^{-16}$ after normalization. Summing over the nonzero target harmonics $|a|\le V^4$ gives a total at most $V^{-8}$.

On an interior strip use the smoothing parameter $U=V^{20}$ and trigonometric order $U^4$. The sum of frequency magnitudes before division by the sparse digit denominators is then at most $R^5$. At the low target, $T R^{100}\le P^2$ implies that the perturbation in the degree of the target is at most $1/(2T)$. At the high target, all digit denominators in that degree divide $b^h$, where $h$ is the first position in the upper linear interval. Writing $T=d b^h$, the extra gap gives $d>V^4$. The numerator of the target mode cannot be canceled by a multiple of $d$. These two alternatives are the inputs of `Many.strip_smooth`, and `Many.strip_total` applies the estimate to the exact original digit functions.

### Choosing the two reflected integer positions

For each old depth $x$, choose a positive integer $c$ so large that $9000/c$ is at most the radius in `Strips.lean`. Then $u=\lfloor L/c\rfloor$ gives $L\le 2cu$ for $L\ge c$. Round the two exponents of $P$ independently. The perturbation estimate in `StripRanges` handles both roundings and a movement of at most $u$ digits at either end of the target. A target block is first selected by pigeonholing all designated places in one power over the partition of $[0,3L)$ into consecutive blocks of length $t$. Any designated place in the chosen block determines which reflected position to use. This ensures that both nonlinear intervals lie in the old region while the selected target lies in a linear interval. The number of nuisance blocks is bounded in terms of $c$, independently of $t$. Consequently the total number of centered directions can be fixed before the charge and the width $t$ are chosen.
