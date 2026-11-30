# Nice numbers research handoff

**The problem.** Find a positive integer $n$ and an integer base $b\ge2$ such that the ordinary base-$b$ digits of $n^2$ and $n^3$, taken together, use each digit label exactly once. Leading zeros are excluded. The known pair is $(b,n)=(10,69)$, since $69^2=4761$ and $69^3=328509$.

**Where the investigation stands.** We found neither a second example nor a proof of uniqueness. We proved that a typical eligible root covers about 63.21% of the alphabet. We also constructed a distribution with no pandigital words that exactly matches many of the statistics one might use to predict a hit. The hard part is bounding the rare event of perfect coverage. Data about typical roots alone give no positive lower bound for its size. An exact search checked one explicitly described family in 19 bases and recovered 69 as its only hit.

**Where to pick up.** The first finite task is to count exact hits and one specific kind of near miss for the easier outputs $n,n^2$ in base 24. Group the labels as $(0,1),(2,3),\ldots,(22,23)$. Count roots where each pair occurs twice in total and exactly two labels are missing. Sections 4 and 5 define the arithmetic sieve and this count precisely. The existing exact-hit count in that base is 60. The fair-label model predicts 1,980 pair-balanced roots missing two labels, and conjecture 1 allows 990–3,960. Report the two counts separately. This tests the final-step heuristic in a setting with known solutions before investing in a proof for squares and cubes. Appendix C supplies an exact baseline and four smaller controls. A general near-miss counter that groups every way to miss two labels would answer a different question.

**Why the work took this direction.** Search methods based on the leading and trailing digits of a root have difficulty determining the middle third of its cube. If the root has $L$ digits, the particularly troublesome cube positions are $L$ through $2L-1$, counting from zero at the units digit. The proposed proof route tracks joint digit counts step by step. The proposed algorithmic route tests several middle positions together. A candidate for a second solution is easy to certify by publishing $b$, $n$, and the two base-$b$ digit lists.

Sections 1–2 contain the proofs, sections 3–4 specify the completed computations, and section 5 gives the ten open problems. The appendices include the auxiliary estimate, the exact search program with factor data, and the independent enumeration of the near misses.

## 1. How much digit information can agree when there are zero pandigital words?

The repository calls this question **H4**. Its proposed target was to match every symmetric digit-count statistic of degree at most $\lfloor b/4\rfloor$, after enforcing the leading-digit and digit-sum rules, while giving the pandigital outcome probability zero. Here is the construction and its proof.

### Statement

Fix $b\ge6$ and positive word lengths $s,c$ with $s+c=b$. Label the $b$ positions, including the first position of each word. For a pair of words $w$, let $h_a(w)$ count the occurrences of digit $a$ across both words. The reference distribution $\mu$ is uniform over pairs satisfying both conditions below.

1. Both first digits are nonzero.
2. The combined digit sum satisfies $\sum_{a=0}^{b-1}a h_a\equiv b(b-1)/2\pmod{b-1}$.

Let $g=\lfloor(b-1)/5\rfloor$. There exists a probability distribution $\nu$ on these same legal pairs with the following three properties.

- **Zero pandigital probability.** Under $\nu$, the event $h_0=h_1=\cdots=h_{b-1}=1$ has probability zero.
- **Matching histogram statistics.** For each symmetric polynomial $Q(h_0,\ldots,h_{b-1})$ of total degree strictly less than $2g$, $\mathbb E_\nu Q=\mathbb E_\mu Q$. Symmetry means that permuting the variables leaves $Q$ unchanged. This covers the proposed degree $\lfloor b/4\rfloor$ for all sufficiently large $b$.
- **Matching position statistics.** At any set of fewer than $g$ prespecified positions, the entire joint distribution of the observed digits is identical under $\nu$ and $\mu$. The positions may span both words.

### Proof

**1. Partition the legal pairs into classes.** Set $G_i=\{5i-4,5i-3,5i-2,5i-1,5i\}$ for $1\le i\le g$. These groups are disjoint and contain only nonzero labels. To determine the class of a word pair, record which positions belong to each $G_i$, the exact sum of the digits in those positions for each $i$, and the exact digits at every remaining position. Every word pair has exactly one such record.

Keep the $\mu$-probability of each class, and keep its entire conditional distribution if it contains no pandigital pair. In a class that contains a pandigital pair, each group occupies five positions, and its required sum is the sum of its five distinct labels. Every assignment within a group that has this sum preserves legality. The combined sum is fixed and every digit in the group is nonzero, even if a position happens to be a leading digit. Thus within this class $\mu$ is a product of **independent, uniform** group assignments.

**2. Count the assignments for one group.** Subtract its smallest label. The five ordered entries now lie in $\{0,1,2,3,4\}$ and sum to 10. By inclusion–exclusion the number of assignments is
$$
[x^{10}](1+x+x^2+x^3+x^4)^5
=\binom{14}{4}-5\binom94+\binom52\binom44=381.
$$
Exactly $5!=120$ are permutations of all five labels. Let $I_i$ indicate a permutation in group $i$. Within the class these are independent Bernoulli variables with $p=\Pr(I_i=1)=120/381<1/2$.

**3. Change the probabilities inside the class.** Define
$$
Z_i=\frac{I_i-p}{1-p},\qquad W=1-\prod_{i=1}^g Z_i .
$$
Each $Z_i$ has mean zero and takes the values $1$ and $-40/87$, so $W\ge0$. Independence and $g\ge1$ give $\mathbb E_\mu[W\mid\text{class}]=1$. Multiply each word pair’s conditional probability by $W$. This defines a probability distribution on the class. On every pandigital pair all $I_i=1$, so $W=0$. After mixing the classes with their original probabilities we obtain $\nu$, with zero pandigital mass.

**4. Identify everything this change leaves invariant.** In a modified class, let $F$ be any function of the assignments in fewer than $g$ groups. At least one group $i$ is absent from $F$. By independence,
$$
\mathbb E_\mu\!\left[F\prod_{k=1}^g Z_k\ \middle|\ \text{class}\right]=0
$$
because the unused factor $Z_i$ has mean zero. Therefore $\mathbb E_\mu[FW\mid\text{class}]=\mathbb E_\mu[F\mid\text{class}]$. Classes that were left untouched also satisfy this equality of expectations. Once the class is fixed, any fewer than $g$ specified positions depend on fewer than $g$ groups. Apply the equality to the indicator of any joint assignment at those positions and average over classes. This proves the position claim.

**5. Prove the degree bound for symmetric polynomials.** Write $P_r=\sum_{a=0}^{b-1}h_a^r$ for $r\ge1$. A symmetric polynomial of total degree at most $t$ is a linear combination of products of power sums with total weighted degree at most $t$, where $P_r$ has weight $r$. To see this directly, symmetrize each monomial. Up to a constant its orbit sum ranges over tuples of *distinct* digit labels. Enforce distinctness by inclusion–exclusion over equalities of labels. Whenever indices are equated their exponents add. The unrestricted sums that result factor as products of $P_r$ with the same total weight.

Now $P_1=b$ is constant. After substituting this value, every product contains at most $\lfloor t/2\rfloor$ nonconstant factors. Within a class, each $P_r$ is itself a constant from the fixed digits plus the sum of $g$ individual group contributions $\sum_{a\in G_i}h_a^r$. Expand the product. Each term depends on at most $\lfloor t/2\rfloor$ groups. If $t<2g$, every term therefore has the same expectation under both laws by step 4. Linearity and averaging over classes prove the histogram claim. This completes the proof.

**What this settles.** Even exact data of both kinds above is compatible with zero pandigital mass. H4 is a theorem about distributions on legal digit words. For actual powers, the identity $(n^2)^3=(n^3)^2$ supplies additional information that these constraints do not encode.

## 2. Typical coverage for actual squares and cubes

Write $\ell_b(x)$ for the number of digits of positive integer $x$ in base $b$, and put $I_b=\{n\ge1:\ell_b(n^2)+\ell_b(n^3)=b\}$. Choose $n$ uniformly from $I_b$. Let $h_a(n)$ count digit $a$ across the two powers.

**Theorem.** For each fixed $j\ge0$, as $b$ grows through bases with nonempty length bands,
$$
\frac1b\#\{0\le a<b:h_a(n)=j\}
\ \xrightarrow{\mathrm{probability}}\ \frac{e^{-1}}{j!}.
$$
The result is uniform after restricting $n$ to any single residue class modulo $b-1$. Consequently it holds after the necessary digit-sum sieve whenever that sieve leaves candidates. A typical root covers **$1-e^{-1}\approx63.21\%$** of the alphabet. The limiting law leaves the number of roots with perfect coverage undetermined.

### Proof

**1. Determine the root interval.** Write $n=b^{L-1+u}$ with $0\le u<1$. The combined length is $5L-3+\lfloor2u\rfloor+\lfloor3u\rfloor$. The cut points $0,1/3,1/2,2/3,1$ give exactly the four possible totals $5L-3,\ldots,5L$. Therefore $b\equiv1\pmod5$ has no band. In a nonempty band $L=\lfloor(b+3)/5\rfloor$ and the individual power lengths $s_e=\ell_b(n^e)$, for $e=2,3$, are fixed with $s_e=eL+O(1)$. The band is one interval in $n$ whose real endpoints differ by a factor of at least $b^{1/6}$. Its number of integers is $b^{L+O(1)}$, also after restriction to any one class modulo $b-1$, uniformly in that class.

**2. Obtain joint uniformity of fixed interior positions.** Fix $0<\delta<1/20$, fixed positive integers $k,A$, and $D=\lceil\delta b\rceil$. Retain positions $D\le i<s_e-D$ in each power, counting the units digit as position zero. For $k$ distinct retained positions and any specified values, we claim the joint probability is
$$
b^{-k}+O_{k,A,\delta}(b^{-A}).
$$
This includes adjacent positions and positions selected from both powers.

To prove the claim, compare $(n^2,n^3)$ with independent integers $U_e$ drawn uniformly from $[0,b^{s_e})$ and padded to $s_e$ digits in this comparison. Digit $a$ at position $i$ tests whether $\{n^e/b^{i+1}\}\in[a/b,(a+1)/b)$. A Fourier mode on the $k$ selected coordinates has integer frequencies $|m_{e,i}|\le H$, with $H$ any fixed power of $b$. Put $\alpha_e=\sum_i m_{e,i}/b^{i+1}$. When $\alpha_2=\alpha_3=0$, the mode is identically one in both models, including cancellations between neighboring positions. Otherwise the reference expectation is zero by a finite geometric sum. The nonzero coefficient has absolute value less than one for large $b$, and its denominator divides $b^{s_e}$.

Let $d$ be the largest $e$ with $\alpha_e\ne0$. Its reduced denominator $q$ satisfies
$$
b^D/(kH)\le q\le b^{s_d-D}.
$$
The first inequality uses $1/q\le|\alpha_d|\le kH b^{-D}$, and the second uses the largest possible position. Write the roots as $n=n_0+ht$ on $N=b^{L+O(1)}$ consecutive integers $t$, where $h=1$ or $b-1$. The phase $\alpha_2 n^2+\alpha_3n^3$ has degree $d$ in $t$ and leading coefficient $h^d\alpha_d$. Since $\gcd(h,b)=1$, its reduced denominator remains $q$. Because $s_d=dL+O(1)$, both $q^{-1}$ and $q/N^d$ are at most $N^{-\sigma}$ for some $\sigma>0$ depending on $\delta$ and all large $b$. The elementary differencing estimate proved in Appendix A bounds the exponential average by $O(N^{-\eta})$ for some $\eta>0$.

For completeness, one can pass from these modes to actual digit intervals as follows. Bound each interval indicator above and below by continuous periodic ramps in $[0,1]$ that differ from it only within $\tau=b^{-A-3}$ of its endpoints. Each ramp has Lipschitz constant at most $1/\tau$. Its Fejér approximation of degree at most $H=\lceil b^{3A+12}\rceil$ has uniform error $O(\log(2H)/(H\tau))$. Indeed the normalized kernel $|\sum_{\ell=0}^{H-1}e^{2\pi i\ell x}|^2/H$ is bounded by $O(\min(H,1/(H\|x\|^2)))$, where $\|x\|$ denotes distance to the nearest integer. Integrating the Lipschitz error against this kernel gives the bound. The Fourier coefficients have modulus at most one. There are at most $(2H+1)^k$ product modes, so their total comparison error is $O((2H+1)^k N^{-\eta})$, smaller than every fixed inverse power of $b$. In the reference model each boundary layer has probability $O(\tau+b^{-D})$ on its equally spaced grid. Taking upper and lower products now proves the claim, since the reference probability is exactly $b^{-k}$.

**3. Count appearances of one or two labels.** There are $B=b-4D$ retained positions. For distinct labels $a,c$, let $H_a,H_c$ count their occurrences there. For fixed nonnegative $r,s$ write $(x)_r=x(x-1)\cdots(x-r+1)$ with $(x)_0=1$. Expanding over ordered, disjoint choices of positions and taking $A>r+s+1$ in step 2 gives, uniformly in the labels,
$$
\mathbb E[(H_a)_r(H_c)_s]=(B)_{r+s}b^{-(r+s)}+o(1)
\ \longrightarrow\ (1-4\delta)^{r+s}.
$$
These are the joint factorial moments of two independent Poisson random variables of mean $\lambda=1-4\delta$. To see that they determine the limit, bounded first moments give tightness, and the higher moment bounds give uniform integrability of each fixed product. Any subsequential limit $(X,Y)$ therefore has these same factorial moments. For $u,v\ge0$, the nonnegative binomial expansion gives $\mathbb E[(1+u)^X(1+v)^Y]=\exp(\lambda u+\lambda v)$, which uniquely determines the independent Poisson law. This works for every sequence of distinct labels.

Thus the mean fraction of labels with exactly $j$ retained appearances tends to $p_j=e^{-\lambda}\lambda^j/j!$. Its second moment tends to $p_j^2$ by the two-label result, with the equal-label diagonal contributing at most $1/b$. The variance tends to zero. Restoring the $4D$ discarded positions changes the counts of at most $4D$ labels. First take $b$ large and then let $\delta$ decrease to zero. The asserted convergence follows, uniformly over the residue classes.

## 3. What the exact search covered

The completed search checked **49,351,472 distinct base–root pairs in 19 selected bases**. Its only hit was $(b,n)=(10,69)$. The coverage was restricted to the following explicit family.

Take $n\in I_b$, let $L=\ell_b(n)$ and $M=b^L-1$, and impose
$$
n^2(n+1)\equiv b(b-1)/2 \pmod{b-1}.
$$
This necessary condition comes from summing the digits of both powers. It also excludes every base $b\equiv3\pmod4$: the modulus is even, the target digit sum is odd, and $n^2(n+1)$ is always even. Require at least one of $n^2,n^3$ to be congruent modulo $M$ to $A b^i+C b^j$ with $|A|,|C|\le b-1$ and $0\le i,j<L$, using distinct positions for two nonzero terms. The zero and single-term cases are included.

The reason for trying this family is that reduction modulo $b^L-1$ adds blocks of $L$ digits. For example, if $n^2=k(b^L-1)$ for $1\le k<b^L$, the two blocks of the square are $k-1$ and $b^L-k$. Padded to $L$ digits in this identity, the low block is the digitwise complement of the high block. Allowing two signed terms perturbs two columns before carrying. The final test always uses ordinary unpadded representations.

| Base | Square qualifies | Cube qualifies | Both qualify | Distinct roots |
|---:|---:|---:|---:|---:|
| 10 | 24 | 24 | 24 | 24 |
| 57 | 13,173 | 21,913 | 0 | 35,086 |
| 58 | 7,912 | 9,902 | 0 | 17,814 |
| 60 | 119,857 | 192,504 | 44 | 312,317 |
| 65 | 14,414 | 13,524 | 0 | 27,938 |
| 70 | 74,931 | 71,803 | 58 | 146,676 |
| 80 | 361,521 | 154,795 | 483 | 515,833 |
| 90 | 312,500 | 1,348,958 | 74 | 1,661,384 |
| 100 | 2,983,100 | 739,695 | 401 | 3,722,394 |
| 105 | 517,552 | 434,245 | 63 | 951,734 |
| 110 | 178,288 | 177,566 | 101 | 355,753 |
| 118 | 387,176 | 648,212 | 93 | 1,035,295 |
| 120 | 12,224,210 | 3,418,877 | 887 | 15,642,200 |
| 125 | 3,440,407 | 394,043 | 25 | 3,834,425 |
| 130 | 598,869 | 596,606 | 119 | 1,195,356 |
| 140 | 2,501,189 | 619,327 | 128 | 3,120,388 |
| 160 | 2,303,303 | 1,150,492 | 195 | 3,453,600 |
| 198 | 307,688 | 75,309 | 0 | 382,997 |
| 260 | 7,885,393 | 5,055,675 | 810 | 12,940,258 |
| **Total** | **34,231,507** | **15,123,470** | **3,505** | **49,351,472** |

**Reproduction.** Appendix B contains the complete Python verifier and all required factorizations. It solves the square and cube congruences separately at each prime power dividing $M$, combines the local roots by the Chinese remainder theorem, and checks each surviving root. Multiplying a root by $b\bmod M$ rotates its power residue by $b^e$ for exponent $e$, which lets the scan share work across rotations. The verifier checks each supplied factorization, including recursive primality certificates, and includes an independent brute-force comparison in nine small bases. The last table column counts the union of the two power conditions. The table records the full earlier run. In preparing this handoff, the embedded program reproduced all nine small brute-force checks and the table entries for bases 10 and 57.

## 4. A base-32 counterexample to automatic near-miss repair

For even $b=2m\ge4$, group labels into $(0,1),(2,3),\ldots,(b-2,b-1)$. A root is **pair-balanced** if each pair supplies exactly two of the $b$ output digits. In that case the digit sum is $2m(m-1)+O$, where $O$ is the number of odd digits. The digit-sum congruence forces $O\equiv m\pmod{2m-1}$. Since $0\le O\le2m$, we get $O=m$. It follows that the number of pairs doubling their even label equals the number doubling their odd label. Call that common number $j$. Exactly $2j$ labels are missing.

Let $Q_j(b)$ count pair-balanced roots in $I_b$ that pass the digit-sum sieve and have that value of $j$. $Q_0$ counts nice roots. For example, $21^2=(671)_8$ and $21^3=(22055)_8$. Each neighboring pair supplies two digits. The missing labels are 3 and 4, so this root contributes to $Q_1(8)$.

Two exhaustive enumerations of the actual square-and-cube problem in base 32 gave exactly six pair-balanced roots. All root values below are decimal.

| $j$ | Missing labels | Count | Roots |
|---:|---:|---:|---|
| 3 | 6 | 2 | 2,162,580,180 and 2,219,325,525 |
| 4 | 8 | 3 | 2,218,910,900, 2,262,143,935 and 3,194,400,270 |
| 6 | 12 | 1 | 3,207,705,221 |

All other levels are empty. Two roots miss six labels and **none misses four**. This disproves descent through every occupied level as a statement for every base. It leaves open the large-base descent proposed below.

The entire root interval is $2^{30}\le n<\sqrt[3]{2^{95}}$. The square has 13 base-32 digits and the cube has 19. The digit-sum test reduces to $31\mid n^2(n+1)$, so $n\equiv0,-1\pmod{31}$. Appendix C gives a second, directly runnable way to enumerate the six roots in those two classes.

## 5. Ten open kindness conjectures

**Impact** scores the contribution to the square-and-cube problem assuming the conjecture is proved. **Difficulty** scores expected research effort. Both run from 1 to 5. The numerical inequalities below are conjectural. The ratios in the following comparison experiment are exact.

Write $A_b$ for the members of $I_b$ passing the digit-sum sieve. For conjectures 2–5, 7 and 9, let $\mathcal B=\{2^k:k\ge3,\ 4\nmid k\}$. These bases have a compatible length interval and a digit alphabet that can be repeatedly bisected. For sufficiently large $b\in\mathcal B$, $A_b$ is nonempty because the band contains a root congruent to $-1$ modulo $b-1$.

**Comparison experiment.** Fix the two positions occupied by each neighboring pair. Choose the label at each position by an independent fair coin, then condition on exactly $m$ odd labels. The weight of level $j$ and the ratio of successive weights are
$$
w_j=\frac{m!}{j!^2(m-2j)!}\,2^{m-2j},\qquad
R_j=\frac{w_{j-1}}{w_j}=\frac{4j^2}{(m-2j+1)(m-2j+2)}.
$$
Choose which pairs double in each direction, then order the two different labels in each remaining pair.

1. **Calibrate the last two missing labels. Impact 3/5, difficulty 2/5.** Use $n,n^2$ as the outputs and define $Q_j^{(1,2)}$ by the analogous length and digit-sum tests, with $n+n^2$ in the congruence. In each of bases 24, 26 and 30, conjecture $Q_1^{(1,2)}>0$ and $1/2\le m(m-1)Q_0^{(1,2)}/(4Q_1^{(1,2)})\le2$. The existing exact-hit counts in these bases are 60, 91 and 866. For base 30 the conjectured interval for $Q_1^{(1,2)}$ is 22,733–90,930, centered in the ratio sense on 45,465. Smaller exact checks give $(Q_0,Q_1)=(0,9),(0,9),(9,127),(10,164)$ in bases 12, 14, 18 and 20 respectively. Appendix C reproduces these smaller checks.

2. **Balance the two halves. Impact 3/5, difficulty 3/5.** For all sufficiently large $b\in\mathcal B$, a fraction at least $c/\sqrt b$ of $A_b$ has exactly $b/2$ output digits below $b/2$, for an absolute $c>0$. This asks for a lower bound at one exact value of a digit count.

3. **Balance all neighboring pairs. Impact 4/5, difficulty 4/5.** Among those half-balanced roots, at least an $e^{-0.75b}$ fraction are pair-balanced, for all sufficiently large $b\in\mathcal B$. Independent uniform labels give the unconditioned probability $b!/[2^{b/2}(b/2)^b]$ and exponential rate about $e^{-0.6534b}$. Conditioning on half balance changes this by a subexponential factor. A possible approach is to split halves into quarters and continue down to pairs.

4. **Descend through the near misses. Impact 4/5, difficulty 5/5.** For every sufficiently large $b\in\mathcal B$ and every $2\le j\le\lfloor m/2\rfloor$, conjecture $Q_{j-1}(b)\ge R_j Q_j(b)/10$. This is a comparison of counts, so a proof can relate distant roots. Section 4 shows why the large-base qualification matters.

5. **Recover the final two labels. Impact 5/5, difficulty 5/5.** For all sufficiently large $b\in\mathcal B$, conjecture $Q_0(b)\ge Q_1(b)/[m(m-1)]$. The fair-label experiment predicts four times this ratio. Together, conjectures 2–5 prove existence in every sufficiently large base in $\mathcal B$. Conjectures 2 and 3 give an occupied level, conjecture 4 rules out a least occupied level above 1, and conjecture 5 rules out 1. Thus $Q_0>0$.

6. **Count collision-free endings. Impact 3/5, difficulty 4/5.** For primes $p\equiv13\bmod20$, let $k=\lfloor p/5\rfloor$. Draw $r$ uniformly modulo $p^k$ with $r\equiv2\bmod p$. Conjecture that all $2k$ labels in the two fixed-width suffixes of $r^2,r^3$ are distinct with probability $(p-2)_{2k-2}p^{-(2k-2)}\exp(o(p))$ as $p\to\infty$. The units are 4 and 8. Appending a root digit $t$ yields new power digits $a+4t$ and $c+12t$ modulo $p$, with offsets fixed by previous digits. After $d$ successful positions in each power, at least $p-4d-1$ choices survive. The overlap of the forbidden choices controls the sharper exponent.

7. **Fit the middle of the cube to the leftover alphabet. Impact 4/5, difficulty 5/5.** For all sufficiently large $b\in\mathcal B$, at least $e^{-0.85b}|A_b|$ roots have distinct digits everywhere outside cube positions $L,\ldots,2L-1$, and every one of those $L$ middle digits is absent from the exterior. Repeats within the middle are allowed. The independent-digit probability of these two conditions is $b!L^L/(L!b^b)=e^{-0.8b+o(b)}$.

8. **Test middle cube digits before enumerating every pair. Impact 4/5, difficulty 5/5.** Put $s=\lfloor L/2\rfloor$, $B=b^s$, and $n=xB+y$ with $0\le y<B$. Given lists of at most $M$ distinct prefixes $x$ and $M$ distinct suffixes $y$, conjecture an exact algorithm listing all $Z$ qualifying pairs in $O(\operatorname{poly}(b)(M^{1.9}+Z))$ bit operations including preprocessing. Require $n\in A_b$. For each suffix use the bottom $s$ digits of each power. For each prefix intersect its interval with the length band, then take the common prefix of the endpoint squares and that of the endpoint cubes, each capped at $s$ positions. The combined forced positions and the $s$ cube positions beginning at $L$ must have distinct labels, counting each position once. For $L=2s$ the middle block is $(3x^2y+\lfloor 3xy^2/B+y^3/B^2\rfloor)\bmod B$ by direct expansion.

9. **Construct roots with 75% coverage. Impact 3/5, difficulty 4/5.** Give a deterministic $\operatorname{poly}(b)$-time algorithm that returns $n\in A_b$ with at least $\lceil3b/4\rceil$ distinct output labels for every sufficiently large $b\in\mathcal B$. Section 2 gives the typical 63.21% baseline. This asks for efficient production of atypical roots.

10. **Classify roots with two constant runs. Impact 3/5, difficulty 4/5.** Suppose the root is $u\ge1$ copies of digit $a$ followed by $v\ge1$ copies of a different digit $c$, with $a\ne0$. Conjecture that $(10,69)$ is the only nice pair of this form. The identity $(b-1)n=a b^{u+v}+(c-a)b^v-c$ reduces analysis of the two powers to sparse expressions and carries. The existing two-symbol search covered bases through 128. A disproof here would exhibit a second nice number.

## Appendix A. The exponential-sum bound used in section 2

Let $P(t)$ have degree $d=2$ or $3$, with reduced leading coefficient $a/q$. Let $S=\sum_{t\in I}\exp(2\pi iP(t))$ for an interval $I$ of $N$ consecutive integers. In the range $1\le q\le N^d$ needed above, for any $\epsilon>0$,
$$
|S/N|^{2^{d-1}}\ \ll_\epsilon\
N^\epsilon(q^{-1}+N^{-1}+qN^{-d}).
$$
Here is a direct proof in the two degrees used.

Put $K(v)=\min(N,1/(2\|v\|))$ with $K(v)=N$ for integral $v$. A geometric sum of length at most $N$ and frequency $v$ has magnitude at most $K(v)$. Expanding $|S|^2$ using the difference of its two indices gives sums with phase $P(t+h)-P(t)$ for $|h|<N$. For a quadratic, the $h=0$ term contributes $N$ and the others have linear coefficient $2ah/q$. For a cubic, apply Cauchy–Schwarz to the sum over $h$, at a cost of at most $2N$, and expand the squared inner sums using the difference $k$ of two indices. Their phases now have linear coefficient $6ahk/q$. The terms with $hk=0$ contribute $O(N^3)$ to $|S|^4$. For $hk\ne0$, an integer $u=|hk|\le N^2$ occurs at most $4\tau(u)$ times, where $\tau$ counts positive divisors. For every $\eta>0$, $\tau(u)\ll_\eta u^\eta$. Indeed $\tau(u)=\prod_{p^a\parallel u}(a+1)$, and $a+1\le p^{\eta a}$ for all sufficiently large primes. The finitely many smaller primes each contribute a bounded extra factor.

Renaming small exponents, both degrees therefore satisfy
$$
|S/N|^{2^{d-1}}\ll_\eta N^{-1}
 +N^{-d+\eta}\sum_{u\le N^{d-1}}K(d!au/q).
$$
Put $q'=q/\gcd(q,d!)$. In each full block of $q'$ consecutive $u$, these frequencies run through the grid of multiples of $1/q'$ modulo one. Summing $K$ gives $O(N+q'\log(2q'))$ by the harmonic sum, also an upper bound for a partial block. There are at most $N^{d-1}/q'+1$ blocks. Insert these estimates, use $q/d!\le q'\le q$, and absorb the logarithm into $N^\epsilon$ by taking $\eta$ small enough. This proves the bound. In particular, if both $q^{-1}$ and $q/N^d$ are at most $N^{-\sigma}$ for fixed $\sigma>0$, then $|S/N|=O(N^{-\eta'})$ for some $\eta'>0$.

## Appendix B. Executable verifier for the modular search

The following Python block is the complete verifier. The C++ block in Appendix C is the complete base-32 and control enumerator. The two blocks can be copied by hand or extracted from this Markdown with the command below. Run in a working directory containing this file under its supplied name.

```sh
python - <<'PY'
from pathlib import Path
source = Path("nice_number_handoff.md").read_text(encoding="utf-8")
fence = chr(96) * 3
for language, name in [("python", "nice_number_search.py"), ("cpp", "pair_counts.cpp")]:
    marker = fence + language + "\n"
    block = source.split(marker, 1)[1].split("\n" + fence + "\n", 1)[0]
    Path(name).write_text(block + "\n", encoding="utf-8")
PY
```

Use Python 3.10 or newer with SymPy. The self-test compares the modular search with direct enumeration in bases 8, 9, 10, 12, 13, 14, 17, 18 and 20. The base-10 result is 24 qualifying roots for each power, 24 in the intersection, and one nice root, 69.

```sh
python -m pip install sympy
python nice_number_search.py --self-test
python nice_number_search.py 10
```

To rerun the 19-base computation in section 3, use the command below. It writes one JSON record per base, with fields for each power, their intersection, the distinct-root total, and any nice roots found. The full run takes substantially more work than the self-test.

```sh
python nice_number_search.py --jobs 4 > nice_number_search.jsonl
```

```python
#!/usr/bin/env python3
"""Search the specified signed, two-digit residue family for nice numbers.

Requires Python 3.10+ and SymPy. Run with no arguments for all certified bases,
with one or more bases for a subset, or with --self-test for small brute checks.
The JSON lines give exact per-power counts and the size of their intersection.
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt, prod
from multiprocessing import Pool
import json

from sympy import factorint, integer_nthroot, nthroot_mod

# Prime powers in b**L - 1, L = (b+3)//5. Verified before each run.
FACTORISATIONS = {
    10: {3: 2, 11: 1},
    57: {2: 5, 5: 3, 7: 1, 13: 1, 29: 1, 31: 1, 103: 1, 577: 1, 3307: 1, 18289: 1},
    58: {3: 2, 5: 1, 7: 1, 13: 1, 19: 1, 59: 1, 163: 1, 673: 1, 3307: 1, 870241: 1},
    60: {7: 1, 13: 1, 37: 1, 59: 1, 61: 1, 241: 1, 277: 1, 523: 1, 1453: 1, 3541: 1},
    65: {2: 6, 79: 1, 911: 1, 2341: 1, 34288365285929: 1},
    70: {3: 1, 23: 1, 43: 1, 71: 1, 20693: 1, 5767847: 1, 2697487717: 1},
    80: {3: 4, 17: 1, 37: 1, 79: 1, 173: 1, 977: 1, 91009: 1, 1109921: 1, 40960001: 1},
    90: {7: 1, 13: 1, 19: 1, 37: 1, 89: 1, 127: 1, 2539: 1, 8011: 1, 8191: 1, 86743: 1, 14363289973: 1},
    100: {3: 2, 11: 1, 41: 1, 73: 1, 101: 1, 137: 1, 271: 1, 3541: 1, 9091: 1, 27961: 1, 1676321: 1, 5964848081: 1},
    105: {2: 3, 13: 1, 1009: 1, 11131: 1, 485689: 1, 1340912959: 1, 3662332210521480889: 1},
    110: {3: 1, 23: 1, 37: 1, 67: 1, 109: 1, 3836381210313298373: 1, 11380601141244515357: 1},
    118: {3: 3, 5: 2, 7: 1, 13: 1, 17: 1, 31: 1, 151: 1, 557: 1, 13807: 1, 194977: 1, 193863853: 1, 193877777: 1, 192784748113: 1},
    120: {7: 1, 11: 2, 13: 1, 17: 1, 41: 1, 241: 1, 601: 1, 1117: 1, 14281: 1, 14401: 1, 345001: 1, 5057561: 1, 178415640633361: 1},
    125: {2: 2, 11: 1, 31: 1, 71: 1, 101: 1, 151: 1, 181: 1, 251: 1, 401: 1, 1741: 1, 3301: 1, 1989151: 1, 9384251: 1, 49892851: 1, 183794551: 1},
    130: {3: 1, 43: 1, 53: 1, 131: 1, 157: 1, 15026311: 1, 24233197: 1, 182713259: 1, 5221695077: 1, 187778547104201: 1},
    140: {3: 1, 17: 1, 29: 1, 43: 1, 47: 1, 139: 1, 1153: 1, 2311: 1, 3529: 1, 454637: 1, 683201: 1, 3235021651: 1, 6081560003: 1, 51718907437: 1},
    160: {3: 1, 7: 1, 17: 1, 23: 1, 53: 1, 97: 1, 641: 1, 25601: 1, 655360001: 1, 25264513505882353: 1, 2966811533800207732119594062113: 1},
    198: {5: 2, 41: 1, 191: 1, 197: 1, 199: 1, 7841: 1, 3158401: 1, 8006441: 1, 25981201: 1, 1536953617: 1, 1544755411: 1, 18183656441: 1, 43091530431153755548398616841: 1},
    260: {3: 2, 7: 1, 29: 1, 37: 1, 53: 1, 157: 1, 3407: 1, 67601: 1, 190321: 1, 761489: 1, 27902356464701775542128163: 1, 95797408231804501003861003861: 1, 7551410157299261563178556594878702484360049: 1},
}


@lru_cache(maxsize=None)
def certify_prime(p):
    """Pocklington's criterion. Factoring proposes divisors, never primality."""
    if p < 10000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    components = factorint(p - 1, limit=14000)
    certified = {int(q): int(k) for q, k in components.items() if certify_prime(int(q))}
    known_part = prod(q**k for q, k in certified.items())
    if (p - 1) % known_part or known_part**2 <= p:
        return False
    return all(any(pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1)//q, p) - 1, p) == 1
                   for a in range(2, 100)) for q in certified)


def root_band(b):
    if b % 5 == 1:
        raise ValueError('This base has no length band')
    length = (b + 3)//5
    square = 2*length - int(5*length - b >= 2)
    cube = b - square
    def ceil_root(v, e):
        r, exact = integer_nthroot(v, e)
        return int(r) + int(not exact)
    lo = max(ceil_root(b**(square-1), 2), ceil_root(b**(cube-1), 3))
    hi = min(ceil_root(b**square, 2), ceil_root(b**cube, 3))
    return length, lo, hi


def nice(n, b):
    if n <= 0:
        return False
    seen = 0
    for v in (n*n, n*n*n):
        while v:
            v, d = divmod(v, b)
            mark = 1 << d
            if seen & mark:
                return False
            seen |= mark
    return seen == (1 << b) - 1


def solver(p, k, e, digit_mod, total):
    """All roots modulo p**k passing the digit-sum test modulo digit_mod."""
    modulus = p**k
    def allowed(x):
        return (x*x*(x + 1) - total) % digit_mod == 0
    if modulus <= 50000:
        table = {}
        for x in range(modulus):
            if allowed(x):
                table.setdefault(pow(x, e, modulus), []).append(x)
        return lambda v: table.get(v, ())
    if k > 1 or e == 2:
        def raw(v):
            return nthroot_mod(v, e, modulus, all_roots=True)
    elif (p - 1) % 3:
        inverse = pow(3, -1, p - 1)
        def raw(v):
            return [pow(v, inverse, p)]
    else:
        # Split the cyclic unit group into its 3-part and prime-to-3 part.
        h = p - 1
        while h % 3 == 0:
            h //= 3
        order = (p - 1)//h
        a = 2
        while pow(a, (p - 1)//3, p) == 1:
            a += 1
        generator = pow(a, h, p)
        corrections = {}
        element = 1
        for _ in range(order):
            corrections.setdefault(pow(element, 3, p), []).append(element)
            element = element*generator % p
        inverse = pow(3, -1, h) if h > 1 else 0
        def raw(v):
            if not v:
                return [0]
            x = pow(v, inverse, p)
            residual = v*pow(x, -3, p) % p
            return [x*y % p for y in corrections.get(residual, ())]
    @lru_cache(maxsize=20000)
    def roots(v):
        values = tuple(int(x) for x in raw(v) if allowed(x))
        if any(pow(x, e, modulus) != v for x in values):
            raise ArithmeticError('Modular root verification failed')
        return values
    return roots


def rotation_orbit(r, step, modulus):
    x = r
    while True:
        yield x
        x = x*step % modulus
        if x == r:
            break


def sparse_orbits(b, length, e, classes):
    """Canonical orbits under multiplication by b**e, with their lengths."""
    m = b - 1
    modulus = b**length - 1
    step = b**e
    shifts = [b**s for s in range(gcd(length, e))]
    orbits = {0: 1}
    def insert(t):
        for shift in shifts:
            r = t*shift % modulus
            if r in orbits:
                continue
            cycle = list(rotation_orbit(r, step, modulus))
            orbits[min(cycle)] = len(cycle)
    for a in range(-m, m + 1):
        if a % m in classes:
            insert(a)
    # Unordered pairs of positions have a cyclic separation at most length//2.
    for distance in range(1, length//2 + 1):
        shift = b**distance
        for c in range(-m, m + 1):
            if c:
                for key in classes:
                    first = -m + (key - c) % m
                    for a in range(first, m + 1, m):
                        if a:
                            insert(a + c*shift)
    return orbits


def roots_crt(rhs, local, modulus):
    terms = []
    for q, weight, f in local:
        roots = f(rhs % q)
        if not roots:
            return ()
        terms.append(tuple(weight*x % modulus for x in roots))
    sums = [0]
    for term in terms:
        sums = [(a + b) % modulus for a in sums for b in term]
    return sums


def scan(b, factors):
    length, lo, hi = root_band(b)
    m = b - 1
    modulus = b**length - 1
    if prod(p**k for p, k in factors.items()) != modulus or not all(map(certify_prime, factors)):
        raise ArithmeticError(f'Uncertified factorisation in base {b}')
    total = b*m//2
    classes = [r for r in range(m) if (r*r*(r+1) - total) % m == 0]
    ordered = sorted(factors.items(), key=lambda pk: (gcd(pk[0]**pk[1], m) == 1, pk[0]**pk[1]))
    hits = set()
    counts = []
    intersection = 0
    square_orbits = {}
    square_tails = set()
    tail_modulus = b**4
    for e in (2, 3):
        keys = {pow(r, e, m) for r in classes}
        orbits = sparse_orbits(b, length, e, keys)
        if e == 2:
            square_orbits = orbits
            square_tails = {v % tail_modulus for rep in orbits
                            for v in rotation_orbit(rep, b*b, modulus)}
        local = []
        for p, k in ordered:
            q = p**k
            u = modulus//q
            local.append((q, u*pow(u, -1, q) % modulus, solver(p, k, e, gcd(q, m), total)))
        count = 0
        for rhs, period in orbits.items():
            for x in roots_crt(rhs, local, modulus):
                for _ in range(period):
                    n = x or modulus
                    if lo <= n < hi:
                        count += 1
                        if nice(n, b):
                            hits.add(n)
                        if e == 3:
                            square_residue = n*n % modulus
                            if square_residue % tail_modulus in square_tails:
                                key = min(rotation_orbit(square_residue, b*b, modulus))
                                intersection += int(key in square_orbits)
                    x = x*b % modulus
        counts.append(count)
    return {'base': b, 'square': counts[0], 'cube': counts[1], 'both': intersection,
            'distinct_roots': sum(counts)-intersection, 'nice': sorted(hits)}


def brute_check(b):
    # Independent reference. Build every positional residue with signed digits
    # directly, and visit all roots of the right length, without modular lifting.
    length = (b + 3)//5
    modulus = b**length - 1
    m = b-1
    singles = {d*b**j % modulus for j in range(length) for d in range(-m, m+1)}
    patterns = {0} | singles
    for i in range(length):
        for j in range(i):
            patterns.update((a*b**i+c*b**j) % modulus
                            for a in range(-m, m+1) for c in range(-m, m+1))
    def digits(v):
        result = []
        while v:
            v, d = divmod(v, b)
            result.append(d)
        return result
    sq = cu = both = 0
    good = []
    for n in range(b**(length-1), b**length):
        if (n*n*(n+1) - b*m//2) % m:
            continue
        powers = digits(n**2) + digits(n**3)
        if len(powers) != b:
            continue
        a, c = n**2 % modulus in patterns, n**3 % modulus in patterns
        sq += a
        cu += c
        both += a and c
        if (a or c) and sorted(powers) == list(range(b)):
            good.append(n)
    expected = dict(base=b, square=sq, cube=cu, both=both, distinct_roots=sq+cu-both, nice=good)
    result = scan(b, {int(p): int(k) for p,k in factorint(modulus).items()})
    if result != expected:
        raise AssertionError((expected, result))
    print(json.dumps(result), flush=True)


def run_base(b):
    return scan(b, FACTORISATIONS[b])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bases', nargs='*', type=int, help='selected certified bases')
    parser.add_argument('--jobs', type=int, default=1, help='parallel workers')
    parser.add_argument('--self-test', action='store_true', help='compare to direct brute force')
    args = parser.parse_args()
    if args.self_test:
        for b in (8, 9, 10, 12, 13, 14, 17, 18, 20):
            brute_check(b)
    else:
        bases = args.bases or sorted(FACTORISATIONS)
        if not set(bases) <= FACTORISATIONS.keys() or args.jobs < 1:
            parser.error('choose a listed base and a positive number of workers')
        with Pool(args.jobs) as workers:
            for result in workers.imap_unordered(run_base, bases):
                print(json.dumps(result), flush=True)
```

## Appendix C. Runnable base-32 enumeration and calibration checks

Use GCC or Clang with C++20 and support for 128-bit integers. The default run prints the six base-32 roots in section 4 and the exact $Q_0,Q_1$ control counts in bases 12, 14, 18 and 20.

```sh
g++ -std=c++20 -O3 pair_counts.cpp -o pair_counts
./pair_counts
```

For the proposed base-24 calibration, run the same executable with argument 24. Arguments 26 and 30 select the larger tasks. These optional runs enumerate every sieve-passing root in the length band. The base-24 control has exactly 7,617,937,806 such roots, so the direct counter is primarily a correctness baseline at that scale.

The two bit masks for digit pairs record which pairs have appeared and which have appeared twice. A third occurrence rejects the candidate immediately. Once all $b$ digits have been consumed and no pair has exceeded two occurrences, every pair must have occurred exactly twice. A separate mask counts the distinct labels. In the controls, the program derives both ends of the length band with integer binary search before applying the digit-sum sieve.

```cpp
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>

using U64 = std::uint64_t;
using U128 = unsigned __int128;

template <class Predicate>
U64 first_true(U64 lo, U64 hi, Predicate test) {
    while (lo < hi) {
        U64 mid = lo + (hi - lo) / 2;
        if (test(mid)) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

U128 ipow(unsigned base, unsigned exponent) {
    U128 value = 1;
    for (unsigned i = 0; i < exponent; ++i) value *= base;
    return value;
}

struct DigitCounts {
    U64 pairs_seen = 0;
    U64 pairs_seen_twice = 0;
    U64 labels_seen = 0;

    template <unsigned Base, class Integer>
    bool add(Integer value, unsigned width) {
        for (unsigned i = 0; i < width; ++i, value /= Base) {
            unsigned digit = static_cast<unsigned>(value % Base);
            U64 pair = U64{1} << (digit / 2);
            if (pairs_seen_twice & pair) return false;
            pairs_seen_twice |= pairs_seen & pair;
            pairs_seen |= pair;
            labels_seen |= U64{1} << digit;
        }
        return true;
    }
};

void square_cube_base32() {
    const U64 lo = U64{1} << 30;
    const U128 cube_limit = U128{1} << 95;
    const U64 hi = first_true(lo, U64{1} << 32, [cube_limit](U64 n) {
        return U128{n} * n * n >= cube_limit;
    });
    for (U64 rem : {U64{0}, U64{30}}) {
        for (U64 n = lo + (rem + 31 - lo % 31) % 31; n < hi; n += 31) {
            DigitCounts h;
            U64 square = n * n;  // n is strictly below 2^32.
            if (h.add<32>(square, 13) && h.add<32>(U128{square} * n, 19))
                std::cout << "base32_root " << n << " missing "
                          << 32 - std::popcount(h.labels_seen) << '\n';
        }
    }
}

template <unsigned Base>
void root_square_control() {
    static_assert(Base % 2 == 0 && Base % 3 != 1 && Base <= 30);
    constexpr unsigned root_width = (Base + 1) / 3;
    constexpr unsigned square_width = Base - root_width;
    const U64 root_lo = static_cast<U64>(ipow(Base, root_width - 1));
    const U64 root_hi = static_cast<U64>(ipow(Base, root_width));
    auto boundary = [root_lo, root_hi](U128 square_bound) {
        return first_true(root_lo, root_hi, [square_bound](U64 n) {
            return U128{n} * n >= square_bound;
        });
    };
    const U64 lo = boundary(ipow(Base, square_width - 1));
    const U64 hi = boundary(ipow(Base, square_width));
    const unsigned mod = Base - 1;
    U64 q0 = 0, q1 = 0;
    for (unsigned rem = 0; rem < mod; ++rem) {
        if ((rem * (rem + 1)) % mod != (Base * mod / 2) % mod) continue;
        for (U64 n = lo + (rem + mod - lo % mod) % mod; n < hi; n += mod) {
            DigitCounts h;
            if (!h.add<Base>(n, root_width)) continue;
            if (!h.add<Base>(U128{n} * n, square_width)) continue;
            unsigned missing = Base - std::popcount(h.labels_seen);
            q0 += missing == 0;
            q1 += missing == 2;
        }
    }
    std::cout << "control " << Base << " Q0 " << q0 << " Q1 " << q1 << '\n';
}

int main(int argc, char** argv) {
    if (argc == 1) {
        square_cube_base32();
        root_square_control<12>();
        root_square_control<14>();
        root_square_control<18>();
        root_square_control<20>();
        return 0;
    }
    if (argc == 2) {
        std::string_view base = argv[1];
        if (base == "24") { root_square_control<24>(); return 0; }
        if (base == "26") { root_square_control<26>(); return 0; }
        if (base == "30") { root_square_control<30>(); return 0; }
    }
    std::cerr << "Usage: pair_counts [24|26|30]\n";
    return 2;
}
```
