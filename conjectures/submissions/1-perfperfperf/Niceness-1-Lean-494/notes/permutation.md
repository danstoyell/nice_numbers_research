# Finite estimates for the joint permutation lemma

Write $m$ for the core length, $h=b-m$ for the exterior size, and $D$ for the residual distinguishable tokens. The estimates here divide the permutation sum by $m!$ for readability. The Lean statements use unnormalized sums. The residual label multiplicities have total absolute deviation from one at most $h+4$.

## Transpositions

Fix an exposed set $E$ including all groups and reserved blocks. In each group $G$ of size $g$, transpose its pivot with each member in turn, including itself. If the character ratio from pivot to each other position differs uniformly from a single unit character $U$ by at most $d$, the averaged multiplier has modulus at most
$$
 g^{-1}\left|\sum_{i\in G}U(e_i)\right|+2d
$$
for each assignment $e$. Suppose $|E|<m$ and
$$
 \left|\sum_{x\in D}U(x)\right|+|E|\le \rho(m-|E|).
$$
Against any nonnegative weight depending only on $E\setminus G$, each cross term in the second moment contributes at most $\rho$ times the total weight. Swap one coordinate with every position outside $E$ and average. The weight and the other coordinate remain fixed. Each diagonal term contributes one. Thus the mean modulus is at most $\theta+2d$ whenever $\theta>0$ and $1+(g-1)\rho\le g\theta^2$. Reindexing the permutation sum successively on disjoint groups multiplies these savings, even with a complex weight on the reserves.

## Sparse support

Charge each position with $b|\gamma|\ge1/2$ at a common reference $q$, including possible rounding ties. Write $k$ for the number charged. Mark such a position if $\delta b|\gamma|\ge1$ or $b\gamma$ lies within $\delta$ of an integer. For $0<\delta\le1/2$ and $\delta^2 b\ge1$, an unmarked charged position is followed by a mark unless it is last in its word. There are at least $(k-2)/2$ marks. Two consecutive uncharged positions give a helper at the first with $b|\gamma|\le\delta$.

Geometric summation and $4|x|\le |e(x)-1|\le8|x|$ for $|x|\le1/2$ bound the normalized alphabet mean at a mark by $4\delta$. Use $g-1$ helpers per mark with $g\delta\ge1$. If $h+gk+4\le\delta b$, the helpers fit and we can take $\rho=10\delta$, $\theta=4\sqrt\delta$, $d=8\delta$. For any $0<\tau\le1$ with $4\sqrt\delta+16\delta\le\tau^2$, the normalized sum has modulus at most $\tau^{k-2}$.

## Dense support and paired blocks

For even $b$, the normalized alphabet mean at a separation $|x|\in[1/(10b),1/2]$ is at most $199/200$. Above $1/b$ this follows by geometric summation. Below it, split the alphabet into two translates of length $b/2$. The chord $|e(bx/2)-1|$ is at least $1/5$, so $|1+e(bx/2)|\le199/100$.

Reserve two blocks, each containing $\ell$ consecutive positions of each word, starting at $0$ and $\ell$ respectively. Put $M\ge4\ell+2K$. Suppose every reference has more than $M$ charged positions, $2(4\ell+2K+1)\le m_2$, and $1000(h+4\ell+2K+4)\le b$. One can select $K$ disjoint separated pairs outside the reserves. Otherwise two consecutive free positions in the square word remain, and every free position is close to the first. Their phases give a common reference of denominator $b-1$ at which every free position is uncharged, a contradiction. Each pair uses $g=2$, $d=0$, $\rho=999/1000$ and $\theta=9999/10000$.

Each reserve is averaged over all $(2\ell)!$ internal orders, allowing tokens to move between the words. The inventory multiplicity bounds the number of orders giving the same pair of integers by four. The sum of squares of the normalized reading probabilities is therefore at most $4/(2\ell)!$. When $(Q+1)^4\le b^\ell$, the two-word large sieve and Cauchy–Schwarz between the reserves bound the normalized dense contribution by
$$
 \left(\frac{9999}{10000}\right)^K\frac{16b^{2\ell}}{(2\ell)!}.
$$
For $K\ge\kappa b$, set $u=\kappa/40000$. If $2\ell\le u^2 b$ and $\kappa b\ge640000$, this is at most $1/2$. Indeed $(ub)^{2\ell}/(2\ell)!\le e^{ub}$ and $u^{-2\ell}\le e^{2\ell/u}\le e^{ub}$, while the pair factor is at most $e^{-4ub}$.
