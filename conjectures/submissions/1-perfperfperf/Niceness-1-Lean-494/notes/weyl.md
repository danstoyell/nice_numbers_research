# The two-frequency estimate in Section 10

The checked endpoint `Niceness.Audit.Weyl.large_average` in
`WeylLarge.lean` proves (1) with constant 1, exponent 1/1000 and
$b\ge400000000$. It accepts any real threshold $e^b\le X\le N^3$
for which either of the two heights is at least $X$. It allows a
real linear twist, arbitrary unit-bounded weights on residues modulo
$B$ and a unit-bounded high weight of variation at most $b^5 B$.

The endpoint `Niceness.Audit.Weyl.masked_average` in
`WeylMasked.lean` includes the congruence, the interval of admissible
lengths, the four outside masks and normalization by the number of
sieved roots. Its exponent is 1/10000. The assumptions are membership in
the specified dyadic family, the same lower bound on $b$, $10w\le L$,
the two word lengths $w+m_j+w$, the lower bound $e^b\le X$, either
frequency high in the sense of `SparseWork.high`, and the unit bounds
on the digit masks. These are the precise inputs needed at the lower edge
of a dyadic shell. No upper bound on $X$ is needed here.

## Proof

1. Write $K=X^{1/1000}$. Then $K^{600}\le X$, $K^{200}\le N$, and
   $b\le K$. Absorb each low remainder into the periodic factor and
   average over translates by $Bi$, with
   $M=\lfloor N/(B^2K^8)\rfloor$ and $0\le i<M$. Summation by parts
   bounds the error of a single translate by $Bi(2+\operatorname{Var} Z)$.
   In particular $M\ge K^{50}$.
2. If the original sum has size at least $N/K$, Cauchy in $n$ removes
   both frozen weights. For one fixed $z<M$, at least $M/K^3$ values of
   $i$ have a difference sum of size at least $N/K^3$. Its phase is
   quadratic in $n$. Set $u=2k_2/A_2$ and $v=3k_3/A_3$. The two
   coefficients are $a=v(i-z)$ and $c=u(i-z)+B(i+z)a$.
3. The elementary linear recurrence lemma uses a short gap between hits
   and counts the preimages of small intervals about the integers. With
   density $1/H$, interval length $R\ge H^2$ and tolerance
   $H^4\varepsilon\le1$, it recovers the slope modulo one to tolerance
   $H^4\varepsilon/R$ after multiplication by a positive integer
   at most $H^2$. The intercept is arbitrary.
4. For a quadratic sum of size at least $N/H$ with $N\ge H^{60}$, the
   same Cauchy step on translates up to $N/H^2$ and linear recurrence
   give $q\le H^7$ and $\|qa\|\le H^{18}/N^2$. Translating by multiples
   of $q$ up to $qN/H^{30}$ freezes the quadratic term and gives
   $\|qc\|\le H^{32}/N$. This uses the same $q$.
5. Put $H=K^3$ and remove the integer shear $B(i+z)\le2N$. One common
   $q\le K^{21}$ occurs on at least $M/K^{25}$ shifts, detecting
   $u(i-z)$ and $v(i-z)$ with respective errors $K^{97}/N$ and
   $K^{97}/N^2$. Apply the linear recurrence lemma to either frequency
   with $H=K^{25}$. The height denominator is at most $3K^{71}$.
   The unnormalized remainder is at most $2K^{197}K^8$, using
   $A_jB^2\le N^j$ and $N\le2MB^2K^8$. Both bounds are strictly below
   $X$. This contradicts either high frequency.
6. For actual digit masks, the sum of the two leading quotients and the
   truncated total digit length is monotone. Every change in the high
   factor increases this integer, giving the required variation bound.
   Additive orthogonality costs at most $b$ for the congruence. The
   proved bound $b^{L-2}\le |A_b|$ costs another $b^2$ for normalization.
   These factors are absorbed by $b\le X^{1/10000}$.

## Replay and provenance

The imports give the following order after the existing dependencies
`LowCurve`, `JointHeight`, `TariffBase` and `LowSieve`.

```text
WeylLinear WeylRecurrence WeylShift WeylCorrelation WeylQuadratic
WeylDifference WeylHeight WeylLarge
WeylMasks WeylSieve WeylVariation WeylMasked
```

Only `WeylLinear.lean` is generated. It uses the geometric-sum lemma
from lines 50–70 of Zeolite's
[Nice3-proof](https://github.com/zeolite311/Nice3-proof/blob/main/lean/Middle.lean).
The generator checks the SHA256 digest, imports the local turn and
first-difference results, and puts the lemma in the project's namespace.
The other files use local imports and Mathlib.

```sh
python3 advance/jointweyl/extract.py scratch/n3/lean/Middle.lean
```

The axiom reports for both endpoints list only `propext`,
`Classical.choice` and `Quot.sound`.
