# Nice-number conjectures

Ten open problems whose resolution would move the question "is 69 the only
nice number?", ranked by how much each would help and how hard it looks.
Written 2026-11-29 as a menu for agents and researchers who want a
well-defined piece of the problem rather than the whole of it.

The problem has resisted direct attack for a structural reason
([PROGRESS.md](../PROGRESS.md)). Uniqueness is almost certainly false, so it
cannot be proved. An existence proof needs control of digits at exponentially
small probabilities, which no theorem about polynomial values provides. A
search needs about 10⁴¹ checks where the second nice number most likely sits
(base ~120), because the middle third of the cube's digits depends on every
digit of the root. The problems below each isolate one piece of that
picture. Some would settle a piece outright; others would rule a route in or
out.

## Notation

- **Base and digits.** b ≥ 2 is the base. ℓ(x) is the number of base-b digits
  of x.
- **Nice.** n is nice in base b if ℓ(n²) + ℓ(n³) = b and the digits of n² and
  n³ together are 0, 1, …, b−1, each exactly once.
- **Candidates.** I_b is the interval of n with ℓ(n²) + ℓ(n³) = b. L is the
  root length (L = ⌊(b+3)/5⌋ for admissible b).
- **Admissible bases.** b ≢ 1 (mod 5) (length) and b ≢ 3 (mod 4) (digit sum).
  No other base is known to be excluded.
- **The model.** E(b) is the refined random-digit expectation of
  [critique/scripts/reachability.py](../critique/scripts/reachability.py):
  the candidate count, times the digit-sum classes, times b!/bᵇ, with exact
  edge corrections. It first exceeds 1 at b = 122.
- **Edges and the middle third.** Fixing n's top j digits fixes the top ≈ j
  digits of n² and n³; fixing n mod bʲ fixes their bottom j digits. Together
  the two ends can certify all of n² and the top and bottom L digits of n³,
  80% of the output. The **middle third** is the cube's digits at positions
  L to 2L−1, which depend on every digit of n from either end.
- **Strictly pandigital.** A number is strictly pandigital in base b if it has
  exactly b digits, each of 0, …, b−1 once. v₂ is the 2-adic valuation.

## The ranking

**Helpfulness (H)**, what a resolution would buy:

| H | Meaning |
|---:|---|
| 5 | Settles the question, or makes the bases where nice numbers should be searchable |
| 4 | Brings a substantial share of the model's probability within reach |
| 3 | First theorem of its kind; a necessary ingredient of a known route |
| 2 | Tests the model in a new regime, or rigorously closes a route |
| 1 | A family, a constant factor, or a finite range |

**Difficulty (D):**

| D | Meaning |
|---:|---|
| 1 | Days of computation with existing tools |
| 2 | A focused project with known techniques |
| 3 | A research problem needing one new idea |
| 4 | A major open problem; partial results plausible |
| 5 | Beyond current methods |

**Score = H × (6 − D).** Ties go to the more helpful problem.

| Rank | ID | Conjecture | Kind | H | D | Score |
|---:|---|---|---|---:|---:|---:|
| 1 | [C1](#c1-pandigital-cubes-follow-the-random-model) | Pandigital cubes follow the random model | calibration | 2 | 1 | 10 |
| 2 | [C2](#c2-pandigital-splits-have-no-fourier-structure-beyond-the-digit-sum) | Pandigital splits have no Fourier structure beyond the digit sum | structure theorem | 2 | 2 | 8 |
| 3 | [C3](#c3-a-local-limit-theorem-for-square-and-cube-digits-in-a-fixed-base) | Local limit theorem for square and cube digits in a fixed base | existence, analogue | 3 | 4 | 6 |
| 4 | [C4](#c4-large-deviations-of-digit-diversity-in-a-growing-base) | Large deviations of digit diversity in a growing base | existence | 3 | 4 | 6 |
| 5 | [C5](#c5-the-middle-third-wall-is-a-theorem-for-certificate-algorithms) | The middle-third wall is a theorem for certificate algorithms | lower bound | 2 | 3 | 6 |
| 6 | [C6](#c6-beating-meet-in-the-middle) | Beating meet-in-the-middle | algorithm | 5 | 5 | 5 |
| 7 | [C7](#c7-a-middle-third-aware-join) | A middle-third-aware join | algorithm | 4 | 5 | 4 |
| 8 | [C8](#c8-roots-with-few-distinct-digits) | Roots with few distinct digits | family exclusion | 1 | 2 | 4 |
| 9 | [C9](#c9-pandigital-squares-and-cubes-exist-in-every-admissible-large-base) | Pandigital squares and cubes exist in every admissible large base | existence, gate | 3 | 5 | 3 |
| 10 | [C10](#c10-an-output-sensitive-clash-free-join) | An output-sensitive clash-free join | algorithm | 1 | 3 | 3 |

**How to read it.**

- **Best value per effort: C1 and C2.** C1 costs only computation; its first
  pass showed a −2.8σ shortfall in bases 10–24 that base 26 did not repeat
  (pooled −1.9σ). C2 has a clear proof
  strategy and would close every congruence- or Fourier-type route to
  uniqueness.
- **The real levers: C6 and C7** for finding an explicit number, **C4** for
  proving existence. All three are probably out of reach; the ones above them
  in the table are the steps that make attempting them sensible.

## The target and the frontier

### C0. The master conjecture (target, unranked)

**Statement.** As b → ∞ through admissible bases,
log N(b) = (1 + o(1)) log E(b) = (1/5 + o(1)) b log b,
where N(b) is the number of nice numbers in base b. In particular every
sufficiently large admissible base has a nice number, and there are
infinitely many.

**Weakest useful form.** N(b) ≥ 1 for some b ≠ 10, that is, 69 is not the
only nice number.

**Status.**
- Every test of the model agrees with it: near misses through base 50, 1,930
  exact (1,2)-nice hits ([D1](../attack/d1-quasi-nice/REPORT.md)), and
  twice- and thrice-nice counts.
- Haskin's Lean development proves that one named hypothesis,
  `ModelPositive`, implies infinitude (Theorems 8–10;
  [literature survey](../attack/literature/REPORT.md)).
- The model puts the median first base with a nice number, above the
  searched range, at about 118. It gives a 98% chance that bases 62–125 hold
  at least one ([odds](../attack/nov29-review/results/odds.txt)).

### F. The frontier (computational, unranked)

**Statement.** No nice number exists in bases 11–65.

**Status.** The public search is complete through base 60 in nice-only mode
and 48% through base 62 (2026-11-29). At its late-November rate it reaches
65 in about three years. The model's chance that F is false is about 0.14%.
This is a computation in progress, not a research problem.

## The conjectures

### C1. Pandigital cubes follow the random model

**Cube-admissible bases.** A strictly pandigital cube n³ has digit sum
b(b−1)/2, so n³ ≡ b(b−1)/2 (mod b−1). This is solvable exactly when b is
even or v₂(b−1) ≡ 1 (mod 3):
- for odd b the right side has 2-adic valuation v₂(b−1) − 1, which must be a
  multiple of 3;
- odd prime powers impose nothing, because the right side is 0 modulo their
  full power in b−1.

Call such bases cube-admissible. Compare Wu's condition for squares in C9.

**Statement.**
- Let P₃(b) be the number of strictly pandigital cubes in base b. For
  cube-admissible b, P₃(b) = (1 + o(1))·E₃(b).
- Here E₃(b) is the number of n with ℓ(n³) = b in the right residue classes
  mod b−1, times (b−1)·b!/bᵇ, times the exact distinctness factors for the
  bottom and top few digits of a cube.
- **Finite form:** for 10 ≤ b ≤ 30, the pooled exact count lies within 2σ of
  the pooled expectation, and the near misses with one or two repeated
  digits match their own predictions.

**Why it matters.**
- Pandigital cubes are the simplest exact distinct-digit event that involves
  every digit of a cube, including the middle third that stops every search
  method.
- The model behind C0 has been tested at exact distinct-digit hits only for
  squares ((1,2)-nice) and only with repeated digits for cubes (twice- and
  thrice-nice).
- **If C1 holds,** the model is confirmed exactly where it matters most.
- **If exact pandigital cubes are systematically rarer than predicted,** cube
  digits carry structure the model ignores. That would be the first such
  evidence in this project, and every nice-number estimate would need
  revisiting.

**First pass (this session): a −2.8σ shortfall in bases 10–24 that base 26
does not repeat.**

The search was exhaustive over every n in bases 6–24 (see
[first-pass data](#first-pass-data-from-this-session)).

| Count, bases 10–24 | Observed | Predicted | Ratio |
|---|---:|---:|---:|
| Exact pandigital cubes | 76 | 104.8 | 0.73 |
| One repeated digit | 98 | ≈103 | 0.95 |
| Two repeated digits | 61,198 | ≈61,060 | 1.00 |

- Only the exact hits fall short. The near misses match, including the
  two-repeat count to 0.2%.
- The near misses share the exact hits' normalisation and edge factors, so a
  plain normalisation error is unlikely.
- The model predicts exactly as many one-repeat near misses as exact hits.
  Measured against that internal control, the hits are 1.7σ low (76 against
  98); against the model they are 2.8σ low (p ≈ 0.003).
- The (1,2) first pass showed a similar gap that a refined model removed. But
  the obvious refinements here (bottom digits of cubes modulo b⁵, top
  digits) have been applied and change the prediction by only 5%.
- A subtler candidate does not explain it either. Valid roots force n³ into
  special residues modulo (b−1)³: in base 24 every valid n is divisible by
  23, so n³ ≡ 0 (mod 23³). A pandigital string meets that only through
  weighted digit sums such as Σ i·dᵢ, which the model takes to be uniform
  over permutations.
  - A Monte Carlo over 4 million random permutations per base puts the
    correction at 0.98–1.01 in every base, and at 1.000 ± 0.001 for the odd
    part of (b+1)² ([cube_model_adic.py](first-pass/cube_model_adic.py)).
  - So permutations are equidistributed modulo these moduli to within 2%, as
    C2 predicts.
- **Base 26 does not repeat it:** 369 against 382.0 expected (−0.7σ). Pooled
  over bases 10–26 the count is 445 against 486.8 (ratio 0.91, −1.9σ). The
  gap now looks like a small-base fluctuation, though one concentrated in
  the exact hits. Bases 27–30 (wider arithmetic) would close it.

**Difficulty 1.**
- Exhaustive counting with 128-bit integers covers bases up to 26 (base 24
  takes about a minute, base 26 about an hour on 4 cores).
- Bases 27–30 need wider arithmetic and a prefix–suffix join; the
  [D1 code](../attack/d1-quasi-nice/qn12.c) adapts directly.

**Helpfulness 2.**

### C2. Pandigital splits have no Fourier structure beyond the digit sum

**Setup.**
- For s + c = b, let 𝒫 be the set of pairs (X, Y): X has exactly s digits, Y
  has exactly c digits, and their b digits together are 0, …, b−1 once.
  These are the possible (n², n³) words.
- For θ = (θ₁, θ₂) in (ℝ/ℤ)², let F(θ) = |𝒫|⁻¹ Σ e(θ₁X + θ₂Y), the sum taken
  over 𝒫.

**Statement (phase concentration).** There are absolute constants c₀, C > 0
with the following property, for every b, every split and every δ > 0. If
|F(θ)| ≥ e^{−δb}, then all but at most Cδb of the b phases θ₁bᵖ (p < s)
and θ₂b^q (q < c) lie in one arc of length c₀/b.

**Consequences.**
- By the ×b dynamics of the phases, this happens only when θ₁ and θ₂ both
  lie near the same digit-sum character j/(b−1), where |F| = 1. The
  neighbourhoods are widened only by O(δb) active positions at the top
  (archimedean) or the bottom (b-adic).
- For every modulus M coprime to b with M ≤ e^{c₁b}, the residues
  (X mod M, Y mod M) are then equidistributed over 𝒫 on the coset the digit
  sum allows, with error e^{−c₂b}.

**Why it matters.**
- This is the "no hidden structure" theorem for the pandigital side.
- It would prove that no congruence or Fourier argument with modulus up to
  exponential size can show 69 is unique. That extends the residue covering
  of [H3](../attack/h3-covering/REPORT.md) (M ≤ b², and M = b+1 in every
  base) and Haskin's Theorem 5 (M = bʲ − 1).
- It also supplies the pandigital half of any circle-method attack on C0 or
  C9.

**Evidence.** At b = 10, over all 2,903,040 splits with (s, c) = (4, 6):

| Frequency | \|F\| |
|---|---|
| (j/9, j/9) | 1 |
| Mismatched (1/9, j/9) | ≈ 0 |
| 300 random θ | ≤ 0.0035 (1/√\|𝒫\| = 0.0006) |
| Archimedean offsets of width ~b^{−s} | decays from 1 to 0.03 |
| b-adic frequencies k/b^m | ≤ 0.11 |

([script](first-pass/pandigital_fourier.py))

**Difficulty 2. Proof sketch** (not yet checked in detail):
1. **Swap averaging.** Fix any perfect matching of the positions. σ and σ
   composed with any product of the matched swaps are equally likely, so
   averaging over the 2^{b/2} swaps gives exactly
   |F(θ)| ≤ 𝔼_σ ∏ |cos(π(σ(q)−σ(p))(w_p − w_q))|.
   The product runs over the matched pairs (p, q), and w denotes the phases.
2. **One pair at a time.** Reveal the value pairs one at a time. The unused
   values always form a uniformly random set. Hence, outside an event of
   probability e^{−cb}, each pair with ‖w_p − w_q‖ ≥ c₀/b contributes a factor
   at most 1 − c₁ in conditional expectation. This needs a short check that
   the average of |cos(π d δ)| over differences d of random pairs is at most
   1 − c₁ once ‖δ‖ ≥ c₀/b.
3. **Matching.** If more than t phases lie outside every arc of length
   2c₀/b, some perfect matching has at least ct such separated pairs.
4. **Conclusion.** |F(θ)| ≤ e^{−ct} + e^{−cb}, which is the statement. The
   leading-digit restrictions change the bound by a constant factor. The arcs then
   follow from the ×b dynamics of the phases.

**Helpfulness 2.**

### C3. A local limit theorem for square and cube digits in a fixed base

**Statement.**
- Fix b ≥ b₀. For n with ℓ(n²) + ℓ(n³) = kb, let v(n) ∈ ℤᵇ count each digit
  value across n² and n³.
- Then v(n) satisfies a local limit theorem, as k → ∞, with the multinomial
  covariance, on the lattice cut out by the digit-sum congruence. This holds
  uniformly for ‖v − k·𝟙‖ = O(√k).
- In particular, for each fixed b ≥ b₀ and every sufficiently large admissible
  k, k-nice numbers (every digit exactly k times) exist. Their number is about
  the band size times k^{−(b−1)/2}.

**Why it matters.**
- It would be the first existence theorem for the (2,3) family.
- Proving it means controlling the joint distribution of every digit
  frequency of a cube, the analytic counterpart of getting past the middle
  third (in a fixed rather than a growing base).
- This is [direction D3](../attack/directions/D3-existence-llt.md).

**Known.**
- Digit sums, one projection of v, are equidistributed for squares
  (Mauduit–Rivat) and for polynomial values in large bases
  (Drmota–Mauduit–Rivat).
- The local distribution of the digit sum of P(n) for deg P ≥ 3 is open (DMR
  Problem 2).
- The base-10 k-nice sequence ([A364024](https://oeis.org/A364024)) and the
  repository's twice- and thrice-nice counts match the model.

**Difficulty 4. Helpfulness 3.**

### C4. Large deviations of digit diversity in a growing base

**Statement.**
- For n ∈ I_b, let D(n) be the number of distinct digit values among n² and
  n³.
- Let J(θ) be the large-deviation rate for the number of occupied boxes when
  b balls fall into b boxes. Typically D ≈ (1 − 1/e)b, and J(1) = 1.
- Then for every fixed θ in (1 − 1/e, 1),
  #{n ∈ I_b : D(n) ≥ θb} = |I_b|·e^{−(J(θ)+o(1))b} as admissible b → ∞.
- θ = 1 is niceness. A version uniform as θ → 1 implies C0.

**Milestones.**
1. Some fixed θ₀ > 1 − 1/e is attained in every large base. Structured roots
   should reach about θ = 0.67: the rational "sweet spot" makes the square
   repeat-free ([p1-structure](../attack/p1-structure/REPORT.md)), and
   Korobov-type bounds for orbits of b modulo q³ could control the cube.
2. The 80% edge condition is attained in every large base: all of n² and the
   top and bottom L digits of n³ are distinct.
3. The full range.

**Why it matters.**
- Every route to C0 must handle events of probability e^{−cb} in a growing
  base, and no theorem of that kind exists for polynomial values.
- Milestone 1 would be the first. A version uniform up to θ = 1 contains C0.

**Difficulty 4** (milestone 1 perhaps 3). **Helpfulness 3.**

### C5. The middle-third wall is a theorem for certificate algorithms

**Model.**
- An algorithm examines candidate sets S = J ∩ (r + mℤ) ∩ I_b, where J is an
  interval and m is any modulus, paying 1 per set.
- For each set it learns the output positions whose digit is constant on S.
- It may discard S when two such digits coincide, split S, or check its
  members one by one at 1 each.
- Prefix enumeration, suffix enumeration, the overlap join, colour coding and
  lattice (arithmetic-progression) certificates all fit this model.

**Statement.** Under the random-digit model, every certificate algorithm that
checks every nice number of base b pays at least e^{(κ−o(1))b} per expected
solution, with κ = (1 + ln 5)/5 ≈ 0.522. That is the 80% ceiling of
[p1-algorithm](../attack/p1-algorithm/REPORT.md).

**Why it matters.**
- It turns the "middle-digit wall" from an observation into a theorem.
- It tells anyone attempting C6 or C7 what cannot work: a successful
  algorithm must use information that is not a constant digit on an
  arithmetic progression.

**Known.**
- The 80% argument for prefix intervals and residue classes mod bʲ.
- Heuristics showing lattice certificates cost at least one input digit per
  certified digit ([middle-digits](../attack/middle-digits/REPORT.md),
  [nov29-review](../attack/nov29-review/REPORT.md) §2c).
- Colour coding approaches κ only as b → ∞.

**Difficulty 3** (the work is the lower bound against general m).
**Helpfulness 2.**

### C6. Beating meet-in-the-middle

**Statement.** There are ε > 0 and an algorithm that lists all nice numbers of
base b in time b^{(1/2−ε)L+o(L)}.

**Why this threshold.**
- Every known exact method builds a list of prefixes or suffixes of at least
  half the root's length, so it costs at least b^{L/2−o(L)}. That is about
  10²⁰ at base 100 and 10²⁵ at base 120. Near base 120 this equals the 80%
  ceiling.
- With ε ≈ 0.15, every base through ~125 could be searched in weeks at the
  public search's late-2026 throughput (our estimate: 10¹⁷–10¹⁸ checks a day).
  The model gives those bases a 98% chance of holding a nice number.
- So a positive answer would very likely produce a second nice number.

**Expected answer.**
- Probably no: the middle third behaves like a pseudorandom function of the
  root's two halves.
- A proof of impossibility in a broad model would be the algorithmic
  counterpart of C5.

**Difficulty 5. Helpfulness 5.**

### C7. A middle-third-aware join

**Statement.**
- Inside an overlap-join bucket, the top entries A and bottom entries C share
  the overlap digits of n.
- The pairs (A, C) whose root n(A, C) has a middle third completing the
  certified digits to a permutation can be listed in time
  Õ(|A| + |C| + output).
- Equivalently, the problem is a **polynomial-window join**. The map
  (A, C) ↦ (middle third of n³) has degree 3 in (A, C), with carries. The
  task is to list the pairs that land in a target set of many windows,
  faster than handling one window at a time.

**Why it matters.**
- The join would certify every digit, so the cost falls to the list sizes,
  about b^{L/2}.
- That is about 10²⁰ checks for base 100, roughly a year at the public
  network's throughput. It would bring the 13% of model probability in bases
  62–100 within reach.
- It does not reach base 120; that needs C6.

**Known.**
- For one target window, output-sensitive algorithms exist: Elkies (2000),
  Stehlé–Lefèvre–Zimmermann (2005), Brisebarre–Hanrot (2026).
- [nov29-review](../attack/nov29-review/REPORT.md) §2c inverts the rotation
  part of a middle window inside a batch, at a cost of one input digit per
  digit.
- No method shares work across the ~b^w·p_w acceptable windows; the
  [literature survey](../attack/literature/REPORT.md) §4 found none.

**Difficulty 5. Helpfulness 4.**

### C8. Roots with few distinct digits

**Statement.** For every r ≥ 2, the only nice number whose root uses at most
r distinct digit values in its own base is 69 in base 10. No repdigit (r = 1)
is nice.

**Known.**
- r = 1 is proved in every base
  ([repdigit-all-bases](../research/repdigit-all-bases.md)).
- r = 2 is verified exhaustively for b ≤ 128
  ([two-digit-roots](../research/two-digit-roots.md)).

**Why it matters.**
- For r < e⁵ ≈ 148 the model's expected count per base, about
  bʳ·r^{b/5}·e^{−b}, tends to zero, so a proof is structural, not
  statistical.
- It would test whether the carry-period methods of the repdigit proof
  extend.
- It removes a negligible slice of candidates.

**Difficulty 2** for r = 2 (carry periods plus finite closure), 4 for general
r. **Helpfulness 1.**

### C9. Pandigital squares and cubes exist in every admissible large base

**Statement.** For all sufficiently large b:
- **(a) Wu's Conjecture 1** ([arXiv:2403.20304](https://arxiv.org/abs/2403.20304)):
  a strictly pandigital square exists iff b is even or v₂(b−1) is odd.
- **(b) The cube analogue** (derived here; not in Wu's paper): a strictly
  pandigital cube exists iff b is even or v₂(b−1) ≡ 1 (mod 3).
- **(c)** A (1,2)-nice number (n and n² together pandigital) exists whenever
  b ≢ 1 (mod 3) and b ≢ 3 (mod 4).

**Why it matters.**
- These are the simplest growing-base pandigital existence problems. A method
  that proves C0 should settle them first; the literature survey calls (a)
  the gate to any existence proof.
- (b) also exercises the cube's middle third.

**Known.**
- (a) is open. Exact counts in [A258103](https://oeis.org/A258103) run
  through base 19 and match the model within ~6%; the smallest examples by
  base are [A340501](https://oeis.org/A340501).
- (b): this session finds pandigital cubes in every cube-admissible base from
  16 to 24, none below 16, and none in the excluded bases 5, 9, 13 and 21. The
  condition is proved necessary above.
- (c): D1 counts 1,930 hits in bases 6–30, at 0.99 of the model.

**Difficulty 5. Helpfulness 3.**

### C10. An output-sensitive clash-free join

**Statement.** Given two families of random subsets of {0, …, b−1}, each of
size 0.1b to 0.3b (the certified digit sets of the overlap join's top and
bottom entries in one bucket), all disjoint pairs can be listed in time
(|𝒜| + |𝒞| + output)·b^{O(1)}.

**Why it matters, and the cap.**
- [nov29-review](../attack/nov29-review/REPORT.md) §2d shows that even a
  perfect clash-free join gains only 2–5 orders of magnitude at bases 57–118,
  because the list sizes then bind.
- A practical bitmap version gains 3–10 times. Either is worth one to five
  bases at the frontier.

**Known.**
- This is an orthogonal-vectors instance in dimension about c·log n. No
  output-sensitive algorithm is known, even for random inputs.
- Colour coding and bit-parallel inverted indices give constant factors.

**Difficulty 3. Helpfulness 1.**

## How the pieces fit

- **Existence route.**
  - C4's uniform version is C0 itself. A circle-method proof would need C2
    for the pandigital side and equidistribution of (n², n³) at exponential
    precision for the polynomial side.
  - C3 and C9 are the natural proving grounds; C4's first milestone is the
    first rung.
- **Search route.**
  - C5 says certificate methods stop at e^{0.522b}.
  - C7 would reach the meet-in-the-middle line (base ~100, 13% of the model's
    probability).
  - Base ~120–125 needs C6.
  - C10 is the only incremental lever left inside the overlap join.
- **Nonexistence route.**
  - C2 closes congruence and Fourier obstructions for moduli up to
    exponential size.
  - C1 and C3 are where a hidden obstruction would first show.
  - A C1 shortfall that returned in bases 27–30 would make structure in
    cube digits worth a direct look; base 26 did not show one.

## First-pass data from this session

**Pandigital cubes.**
- Exhaustive search over every n with ℓ(n³) = b in the cube-admissible
  residue classes ([code](first-pass/pandigital_cubes.c)).
- All witnesses below were re-verified in Python.
- Expectations use the edge-refined model
  ([cube_model_edges.py](first-pass/cube_model_edges.py)).

| b | Predicted | Exact hits | 1 repeat | 2 repeats |
|---:|---:|---:|---:|---:|
| 6–8 | 0.70 | 0 | | |
| 10 | 1.18 | 0 | | |
| 11 | 0.46 | 0 | | |
| 12 | 0.59 | 0 | | |
| 14 | 0.97 | 0 | 2 | 134 |
| 15 | 1.25 | 0 | 0 | 228 |
| 16 | 1.59 | 1 | 1 | 369 |
| 17 | 9.26 | 7 | 10 | 2,509 |
| 18 | 3.20 | 1 | 3 | 1,063 |
| 19 | 13.66 | 10 | 14 | 5,373 |
| 20 | 6.62 | 7 | 7 | 2,967 |
| 22 | 14.18 | 12 | 18 | 8,734 |
| 23 | 21.10 | 20 | 16 | 14,729 |
| 24 | 30.79 | 18 | 27 | 25,092 |
| **10–24** | **104.8** | **76** | | |
| 26 | 382.0 | 369 | | |
| **10–26** | **486.8** | **445** | | |

Example: in base 16, 2457690³ has digits 12, 14, 0, 4, 2, 11, 3, 5, 6, 7, 9,
13, 1, 15, 10, 8.

**Near misses.** With a digit sum that is still correct, a cube with one
repeated digit must repeat 0 or b−1 and miss the other. So the model predicts
as many one-repeat near misses as exact hits.
- Crude-model ratios (observed ÷ predicted, bases 14–24, before the common
  ≈0.95 bottom-digit factor): exact 0.70, one repeat 0.90, two repeats 0.95
  ([cube_model_nearmiss.py](first-pass/cube_model_nearmiss.py)).
- After the common factor: 0.73, 0.94 and 1.00.
- The bottom-digit factor is stable from b³ to b⁵
  ([cube_bottom_digits.py](first-pass/cube_bottom_digits.py)).

**Pandigital Fourier check.** The b = 10 numbers in C2 come from
[pandigital_fourier.py](first-pass/pandigital_fourier.py).

## Files

- `README.md`: this document.
- `first-pass/pandigital_cubes.c`: exhaustive counter of pandigital cubes and
  their near misses (`clang -O3 -o pc pandigital_cubes.c -lpthread -lm`, then
  `./pc B THREADS`; B ≤ 26).
- `first-pass/cube_model_edges.py`: edge-refined model for exact hits.
- `first-pass/cube_model_nearmiss.py`: exact combinatorial model for hits and
  for one- and two-repeat near misses.
- `first-pass/cube_bottom_digits.py`: distinctness factors for the last 2–5
  digits of cubes.
- `first-pass/cube_model_adic.py`: Monte Carlo correction factors for the
  (b−1)-adic and (b+1)-adic structure of permutations.
- `first-pass/pandigital_fourier.py`: the C2 check at b = 10.
