# Twelve nice-number conjectures: merged shortlist

Merged from two independent lists:
- **C-numbers:** this folder's [README.md](README.md).
- **K-numbers:** another agent's *Ten kindness conjectures*, shared by the
  repository owner.

**Selection rules.**
1. Each problem must score reasonably on helpfulness (H) and difficulty (D),
   both on 1–5 scales with score = H × (6 − D), as in the README.
2. Each must be **objectively resolvable**: a precise statement that a proof,
   a counterexample, a finite computation, or an algorithm with a proven
   bound would settle checkably.

**Status.** Every item was spot-checked for triviality; none was solved. The
ratings are mine, and where they differ from the source's, the entry says
why.

| # | Conjecture | From | Settled by | H | D | Score |
|---:|---|---|---|---:|---:|---:|
| 1 | Pandigital cube counts in bases 27, 28, 30 match the model to 10% | C1 | exhaustive count | 2 | 2 | 8 |
| 2 | The last two missing labels for (n, n²) in bases 24, 26, 30 | K1 | exhaustive count | 2 | 2 | 8 |
| 3 | Pandigital splits have no Fourier structure beyond the digit sum | C2 | proof | 2 | 2 | 8 |
| 4 | Two constant runs: only 69 | K10 (replaces C8) | proof or counterexample | 2 | 3 | 6 |
| 5 | Collision-free endings of r² and r³ in prime bases | K6 | proof | 2 | 3 | 6 |
| 6 | Atypically diverse roots exist in every large base | C4 + K9 | proof | 2 | 3 | 6 |
| 7 | k-nice numbers exist in every fixed base for large k | C3 | proof | 3 | 4 | 6 |
| 8 | A subquadratic join through the middle of the cube | K8 + C7 | algorithm with proof | 3 | 4 | 6 |
| 9 | Recover the last two labels | K5 | proof | 5 | 5 | 5 |
| 10 | Beat meet-in-the-middle | C6 | algorithm with proof | 5 | 5 | 5 |
| 11 | Exact balance between the two alphabet halves | K2 | proof | 2 | 4 | 4 |
| 12 | The middle of the cube uses the leftover alphabet | K7 | proof | 4 | 5 | 4 |

## Notation

- **Base and digits.** b is the base, and ℓ(x) is the number of base-b digits
  of x.
- **Nice.** n is nice if ℓ(n²) + ℓ(n³) = b and the two powers together use
  0, …, b−1 once each.
- **Candidate roots.** I_b is the set of roots with the right total length.
  A_b is the subset that also satisfies the digit-sum condition
  n²(n+1) ≡ b(b−1)/2 (mod b−1). L is the root length.
- **Admissible bases.** b ≢ 1 (mod 5) and b ≢ 3 (mod 4).
- **The power-of-two family.** ℬ = {2ᵏ : k ≥ 3, 4 ∤ k}.
- **Labels and pairs.** For even b = 2m, group the labels into the pairs
  (0,1), (2,3), …, (b−2, b−1).
  - A root is **pair-balanced** when each pair accounts for exactly two output
    positions.
  - Q_j(b) counts the pair-balanced roots in A_b with exactly j pairs
    doubling their even label and j doubling their odd label. Q₀ counts nice
    roots.
  - Under fair random labels, Q_{j−1}/Q_j = R_j = 4j²/((m−2j+1)(m−2j+2)).

## The conjectures

### 1. Pandigital cube counts (C1, finite form)

**Statement.**
- Let P₃(b) be the number of n for which n³ has exactly b digits, each of
  0, …, b−1 once.
- Let E₃(b) = N(b)·(b−1)·b!/bᵇ·β(b). Here N(b) counts the n with ℓ(n³) = b
  and n³ ≡ b(b−1)/2 (mod b−1). β(b) is the share of residues t mod b³ whose
  cube t³ mod b³ has three distinct digits, divided by (1−1/b)(1−2/b).
- **Conjecture:** P₃(27) + P₃(28) + P₃(30) lies between 0.9 and 1.1 times
  E₃(27) + E₃(28) + E₃(30) = 112.0 + 1,728.8 + 497.3 = 2,338.1.
- Base 29 has no admissible residue, because v₂(28) = 2.

**Spot check.**
- The test is real, not a formality. Bases 10–24 came in 27% low, and base 26
  came in at 369 against E₃ = 384.3 ([README](README.md), C1).
- The pooled expectation has Poisson noise of about 2%, so the 10% window
  fails only if the model is genuinely off.
- Settling it needs integer arithmetic beyond 128 bits and a few days of CPU
  without pruning.

### 2. The last two missing labels for (n, n²) (K1)

**Statement.**
- Define Q_j^{(1,2)} as above, but for the output pair (n, n²), using that
  pair's length condition and the digit-sum condition on n + n².
- **Conjecture:** for each b in {24, 26, 30}, Q₁^{(1,2)} > 0 and
  1/2 ≤ m(m−1)·Q₀^{(1,2)} / (4·Q₁^{(1,2)}) ≤ 2.
- The known exact hits are Q₀ = 60, 91 and 866
  ([D1](../attack/d1-quasi-nice/REPORT.md)). The fair-label predictions for
  Q₁ are 1,980, 3,549 and 45,465.

**Spot check.**
- The source's smaller controls fit the window: ratios 1.28 at base 18 and
  1.37 at base 20.
- Nothing forces the ratio near 1, so it is a genuine test of the scale that
  item 9 needs.
- The D1 search code can count it once it records which pair each repeated
  label belongs to.

### 3. Pandigital splits have no Fourier structure beyond the digit sum (C2)

**Statement.**
- For s + c = b, let 𝒫 be the pairs (X, Y) with ℓ(X) = s and ℓ(Y) = c whose
  digits together are 0, …, b−1 once.
- Let F(θ) = |𝒫|⁻¹ Σ e(θ₁X + θ₂Y), the sum taken over 𝒫.
- **Conjecture:** there are absolute constants c₀, C > 0 such that
  |F(θ)| ≥ e^{−δb} implies that all but Cδb of the phases θ₁bᵖ (p < s) and
  θ₂b^q (q < c) lie in one arc of length c₀/b.
- Consequence: (X mod M, Y mod M) is equidistributed on the coset the digit
  sum allows, for all M coprime to b up to e^{c₁b}.

**Spot check.**
- The statement is consistent with the cases computed by hand:
  - Two equal clusters of phases at 0 and ½ (leading-digit rules ignored)
    give |F| = C(b/2, b/4)/C(b, b/2), about 2^{−b/2}.
  - A single outlying phase costs about a factor 1/b.
- Numerics at b = 10 agree.
- The README has a four-step proof sketch, so the problem is not trivial but
  looks tractable.

### 4. Two constant runs (K10; replaces C8)

**Statement.**
- Suppose the base-b expansion of n is u ≥ 1 copies of a followed by v ≥ 1
  copies of c, with a ≠ c and a ≠ 0.
- **Conjecture:** the only nice root of this form is 69 in base 10.
- Starting identity: (b−1)n = a·b^{u+v} + (c−a)·bᵛ − c.

**Spot check.**
- The two-symbol search, which allows any arrangement of the two symbols,
  already covers b ≤ 128, so a counterexample would need b > 128
  ([two-digit-roots](../research/two-digit-roots.md)).
- The carry-period method of the
  [repdigit proof](../research/repdigit-all-bases.md) should dispose of long
  runs. Short runs are the real work, and even the one-run case needed a
  computer-assisted proof.

### 5. Collision-free endings of the two powers (K6)

**Statement.**
- Take a prime p ≡ 13 (mod 20) and set k = ⌊p/5⌋.
- Draw r uniformly modulo pᵏ with r ≡ 2 (mod p). Let P_p be the probability
  that the bottom k digits of r² and of r³ (zeros included) are 2k distinct
  values.
- **Conjecture:** P_p = (p−2)_{2k−2}/p^{2k−2}·exp(o(p)), where (x)_t is the
  falling factorial.

**Spot check.**
- Each power alone has uniform digits, because r ↦ r² and r ↦ r³ are
  bijections on the class r ≡ 2 (mod p). So everything rests on the joint
  law.
- At each depth the two new digits satisfy y ≡ 3x + κ (mod p), where κ is set
  by the lower digits.
- The conjecture is that the overlap #{u ∈ U : 3u + κ ∈ U}, for the set U of
  digits used so far, averages its random value |U|²/p on the exponential
  scale.
- The union bound gives only a weaker lower bound. H is rated 2, not the
  source's 3, because bottom-list sizes can also be computed directly for any
  given base.

### 6. Atypically diverse roots (C4 milestone, merged with K9)

**Statement.**
- **Conjecture:** there is a fixed θ > 1 − 1/e ≈ 0.632 such that, for every
  sufficiently large admissible b, some n ∈ I_b uses at least θb distinct
  digit values across n² and n³.
- K9 is a stronger, constructive variant: for b ∈ ℬ, a deterministic
  algorithm running in poly(b) bit operations outputs such an n with
  θ = 3/4.

**Spot check.**
- A typical root gets (1 − 1/e)b + O(√b), so the statement needs either a
  construction or control of an exponentially rare event.
- Rational "sweet-spot" roots should give about 0.67b. Proving that needs
  digit equidistribution along orbits of b modulo q³ that standard
  exponential-sum bounds do not obviously supply.

### 7. k-nice numbers in a fixed base (C3)

**Statement.**
- **Conjecture:** for each fixed base b ≥ b₀ there are k-nice numbers (n² and
  n³ together use every digit exactly k times) for every sufficiently large k
  whose length and digit-sum conditions are satisfiable.
- The expected route is a local limit theorem for the digit-count vector of
  (n², n³).

**Spot check.**
- No construction is known. The base-10 sequence
  [A364024](https://oeis.org/A364024) is computed by search.
- The one-dimensional analogue for cubes, the local distribution of digit
  sums of P(n) for deg P ≥ 3 (Drmota–Mauduit–Rivat Problem 2), is itself open.

### 8. A subquadratic join through the middle of the cube (K8, merged with C7)

**Statement.**
- Set s = ⌊L/2⌋ and B = bˢ, and write n = xB + y with 0 ≤ y < B.
- The input is lists of at most M distinct prefixes x and M distinct
  suffixes y.
- A pair passes the test when three things hold:
  - n ∈ A_b;
  - the digits forced by the ends (the bottom s digits of each power from y,
    and the common leading digits of the endpoint powers of x's interval,
    capped at s) are collectively distinct;
  - those forced digits are also distinct from the s cube digits starting at
    position L.
- **Conjecture:** for some δ > 0, an exact algorithm reports all Z passing
  pairs in O(poly(b)·(M^{2−δ} + Z)) bit operations, including preprocessing.

**Spot check.**
- The source proposed exponent 1.9 (δ = 0.1). With M ≈ b^{L/2} (about 10²⁵ at
  base 120), M^{1.9} ≈ 10^{47.5}, which is slower than the existing overlap
  join (about 10^{41.6} for that base).
  - δ ≳ 0.35 is needed to beat current methods.
  - δ near 1 reaches the meet-in-the-middle line, where bases up to about 100
    become searchable.
  - Any δ > 0 would still show that work can be shared across middle-digit
    windows, which no method does today.
- Orthogonal-vector speedups do not apply, because the middle digits are not
  a coordinatewise test on x and y.

### 9. Recover the last two labels (K5)

**Statement.**
- **Conjecture:** for all sufficiently large b ∈ ℬ, Q₀(b) ≥ Q₁(b)/(m(m−1)).
- The fair-label value of Q₀/Q₁ is 4/(m(m−1)), so this allows a fourfold
  arithmetic penalty.

**Spot check.**
- The statement holds trivially at b = 32, where Q₀ = Q₁ = 0.
- It is likely to fail at moderate b in ℬ by chance. At b = 128 the model
  gives about 0.4 expected nice roots (roughly a two-in-three chance of none)
  against hundreds at level 1. So the threshold is real, and only a proof can
  settle the statement.
- Combined with Q₁(b) > 0 it yields a nice number. It is the decisive step of
  the source's descent argument (see Notes).

### 10. Beat meet-in-the-middle (C6)

**Statement.**
- **Conjecture:** there are ε > 0 and an algorithm, with a proven running
  time, that lists all nice numbers of base b in b^{(1/2−ε)L+o(L)} bit
  operations.

**Spot check.**
- Every known exact method materializes half-length prefix or suffix lists,
  so it costs at least b^{L/2}: about 10²⁰ at base 100 and 10²⁵ at base 120.
- ε ≈ 0.15 would put every base through about 125 within weeks of the public
  search's throughput. The model gives those bases a 98% chance of holding a
  nice number.
- A heuristic running-time analysis does not count.

### 11. Exact balance between the two alphabet halves (K2)

**Statement.**
- **Conjecture:** for all sufficiently large b ∈ ℬ, at least c·|A_b|/√b roots
  have exactly b/2 output digits below b/2, for an absolute c > 0.

**Spot check.**
- For b = 2ᵏ this counts the zero high bits of the k-bit blocks of n² and n³.
- Those blocks include the middle of the cube, so a proof needs a local limit
  theorem that involves cube digits. Its fixed-base analogue (DMR Problem 2)
  is open, so D is rated 4, not the source's 3.

### 12. The middle of the cube uses the leftover alphabet (K7)

**Statement.**
- Reserve the cube positions L, …, 2L−1.
- **Conjecture:** for every sufficiently large b ∈ ℬ, at least
  e^{−0.85b}·|A_b| roots satisfy both:
  - the b − L output digits outside the reserved positions are distinct;
  - every reserved digit is one of the L labels absent from that exterior.
- Random digits give exactly b!·L^L/(L!·bᵇ) = e^{−0.8b+o(b)}.

**Spot check.**
- Such a root is nice except for repeats inside the middle of the cube, the
  region every search method is stuck on.
- It is an exponential-scale existence statement, so D is 5.

## Cut, and why

| Item | Reason |
|---|---|
| K3: pair balance holds for at least e^{−0.75b} of the half-balanced roots | Same exponential-scale difficulty as item 12 but further from niceness; mainly a link in the descent chain |
| K4: descent through the near-miss levels | As hard as the whole problem, and the source's own base-32 data violates it (level 2 empty, level 3 not), so its threshold is unknown |
| C9: Wu's pandigital-square conjecture and its cube analogue | Well posed but D = 5, and a gate rather than progress |
| C5: lower bound for certificate algorithms | Stated relative to the random-digit model, so it is not an objective statement about integers as written |
| C10: output-sensitive clash-free join | Even a perfect solution is capped at 2–5 orders of magnitude |
| C8: roots with at most r distinct digits | Replaced by item 4, which is narrower and still contains 69 |
| C0 (master conjecture), F (frontier through base 65) | The goal itself, and a computation already running in the public search |

## Notes

- **The source's descent chain.** If K2, K3, K4 and K5 all hold, a nice number
  exists in every sufficiently large base in ℬ. Take the least level with
  Q_j > 0: K4 rules out j ≥ 2, and K5 rules out j = 1. Two of the four links
  (K3, K4) were cut for difficulty, so the chain survives here as a framework
  rather than a target.
- **Ratings changed from the sources.**
  - Item 8 (K8): H lowered and the exponent generalized, since 1.9 would not
    beat current methods.
  - Item 11 (K2): D raised to 4, because it involves cube digits.
  - Item 5 (K6): H lowered to 2.
  - Item 1 (C1): now an exact pass/fail test with numbers attached.
