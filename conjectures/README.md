# The niceness conjectures

Twelve open problems whose resolution would move the question "is 69 the
only nice number?", in decreasing order of importance. Each is stated precisely
enough that a proof, a counterexample, a finite computation, or an algorithm
with a proven bound would settle it checkably.

**Why break the problem up.** It has resisted direct attack for structural
reasons ([PROGRESS.md](../PROGRESS.md)):
- Uniqueness was almost certainly false, so it could not be proved. Item 1's
  proof now shows it is false.
- An existence proof needs control of digits at exponentially small
  probabilities. Item 3 gave the first such control, middle third included,
  but only for a test on each middle digit separately, not for the middle
  digits being distinct from each other. Item 1's proof, built on it,
  controls distinctness too.
- A search would need about 10⁴¹ checks near base 120, where a second nice
  number most likely sits. The middle third of the cube's digits depends on
  every digit of the root.

Each problem below isolates one piece of that picture.

**69 is not the only nice number.** The proof of item 1 (perfperfperf,
23 December 2026, checked in Lean) shows that every large enough base 2^k
with k ≥ 3 and 4 ∤ k has nice numbers. The threshold is not explicit, and no
second nice number has been found.

**Settled so far.** Ten of the twelve (see each one's status):
- 1, proved by perfperfperf and checked in Lean;
- 3, 7 and 11, proved by zeolite and checked in Lean;
- 5, 6 (both forms) and 10, proved by wasabipesto and checked in Lean;
- 8 and 9, settled by wasabipesto's exhaustive counts;
- 2, disproved as posed by perfperfperf and checked in Lean.

The rest are open. wasabipesto's work is in
[wasabipesto-bot/niceness-conjectures](https://github.com/wasabipesto-bot/niceness-conjectures); its written
proofs have not been refereed by a human mathematician.

## Notation

- **Base and digits.** b is the base, and ℓ(x) is the number of base-b digits
  of x.
- **Nice.** n is nice if ℓ(n²) + ℓ(n³) = b and the two powers together use
  0, …, b−1 once each.
- **Candidate roots.** I_b is the set of roots n with ℓ(n²) + ℓ(n³) = b.
  Every such root has L digits, but not every L-digit root is in I_b.
  A_b is the subset that also satisfies the digit-sum condition
  n²(n+1) ≡ b(b−1)/2 (mod b−1). L = ⌊(b+3)/5⌋ is the root length.
- **Admissible bases.** b ≢ 1 (mod 5) and b ≢ 3 (mod 4).
- **The power-of-two family.** ℬ = {2ᵏ : k ≥ 3, 4 ∤ k}, the powers of two that
  admit roots.
- **Middle third.** The cube positions L, …, 2L−1, counted from 0 at the units
  digit. Search methods working from the two ends of the root cannot reach
  them.
- **Pair-balanced roots.** For even b = 2m, group the labels as (0,1),
  (2,3), …, (b−2, b−1). A root is **pair-balanced** if each pair supplies
  exactly two output digits.
  - The digit-sum rule then forces exactly m odd digits. So as many pairs
    double their even label as double their odd label; call that number j.
    Exactly 2j labels are missing.
  - Q_j(b) counts these roots in A_b; Q₀ counts nice roots.
  - Under fair random labels, Q_{j−1}/Q_j = R_j = 4j²/((m−2j+1)(m−2j+2)).

**A constraint on every existence proof.**
- There is a distribution on legal digit words with **no** pandigital
  outcomes that still matches the uniform model on every symmetric
  digit-count statistic of degree below 2⌊(b−1)/5⌋, and on the joint law of
  any fewer than ⌊(b−1)/5⌋ fixed positions
  ([H4](../attack/h4-typical-coverage/REPORT.md)).
- So proofs of the existence statements below (1, 3, 5, 6, 10) cannot rest on
  such statistics alone. They must use the arithmetic of actual powers,
  including (n²)³ = (n³)².

## The conjectures

### 1. Recover the last two labels

**Statement.** For all sufficiently large b ∈ ℬ,
Q₀(b) ≥ Q₁(b) / (m(m−1)).

**Why it matters.**
- The fair-label value of Q₀/Q₁ is 4/(m(m−1)), so this allows a fourfold
  arithmetic penalty for completing a one-swap near miss.
- Together with Q₁(b) > 0 it gives a nice number in base b.
- It is the decisive step of a descent argument: if pair-balanced roots exist
  and Q_{j−1} ≥ R_j·Q_j/10 holds at every level 2 ≤ j ≤ m/2, existence
  follows in every large base of ℬ.

**Status: proved** by perfperfperf (Manifold), 23 December 2026, checked in
Lean ([submissions/1-perfperfperf](submissions/1-perfperfperf/)).
- **Method.** The proof compares Q₀ and Q₁ each with the count random digits
  predict, M = |A_b|·(b−1)·b!/bᵇ. For every large b ∈ ℬ it shows that the
  number of nice roots is at least 11M/25, and that each of the m(m−1) kinds
  of one-swap near miss is at most 41M/100. Comparing the two gives the
  statement. The estimates follow the route of perfperfperf's written
  disproof of 2: a contour integral turns "all digits distinct" into a
  coefficient of a product of digit functions, a projection onto rational
  phases handles the main term, and product estimates for the digits of
  squares and cubes bound the rest. It is built on zeolite's Lean proof of 3:
  39 of its 494 modules are generated from zeolite's sources.
- **Checked.** `Niceness.conjecture_one : Niceness.conj1`, with no extra
  hypotheses, against the statement files, which the package copies byte for
  byte. Built independently on 23 December 2026 with Lean 4.36.0 and Mathlib
  v4.36.0: no errors and no `sorry`, `#print axioms` lists only `propext`,
  `Classical.choice` and `Quot.sound`, and Lean's `leanchecker` accepted all
  494 modules ([logs](submissions/1-perfperfperf/build-2026-12-23/)). On
  24 December a fresh kernel replay accepted everything the proof uses, from
  Lean's core through all of Mathlib
  ([corollaries](submissions/1-perfperfperf/corollaries/)).
- **What it gives.** 69 is not the only nice number: the count inside the
  proof says every large enough base of ℬ has nice numbers, at least 11/25 as
  many as random digits predict, so there are infinitely many. That is now a
  compiled theorem of its own, `every_large_base`, derived from the package on
  24 December ([corollaries](submissions/1-perfperfperf/corollaries/)): every
  large enough base 2^k with k ≥ 3 and 4 ∤ k has an n whose square and cube
  use each digit once. It also settles 2 as posed, and it skips the
  descent above: the count gives nice roots directly.
- **What it does not give.** The threshold is not explicit, so it says
  nothing about any base a search can reach, and no second nice number is
  exhibited. It gives no algorithm, so the search problems (2 better posed,
  and 4) are still open.

Before the proof:
- The statement holds trivially at b = 32, where Q₀ = Q₁ = 0.
- Base 32 also shows the "large b" qualifier is essential. Its six
  pair-balanced roots sit at levels 3, 3, 4, 4, 4 and 6, with levels 1 and 2
  empty.
- It probably fails by chance at moderate b in ℬ: at b = 128 the model
  expects about 0.4 nice roots against hundreds at level 1.
- Item 8 calibrates the factor m(m−1) in an easier setting.
- **Calibration (wasabipesto, 11 December 2026).** From the
  counts that settle items 8 and 9:
  - pandigital cubes give 0.975 exact hits per one-repeat near miss, against
    0.995 in the model;
  - for (n, n²) at base 30 the last step runs at 0.895 ± 0.031 of the fair
    rate, against 0.960 from a model with the true edge digits.
  - Neither is near the fourfold allowance, but both are small bases.
- D. Zelenskii (12 December 2026) asked whether the descent condition can
  hold at every level j ≥ 2, since the counts should reverse at high levels.
  The condition is measured against R_j, which already grows large as j nears
  m/2, so the reversal is built in. But the range was loose: levels run only
  to j = m/2, and R_j divides by zero at j = m/2 + 1. The descent now says
  2 ≤ j ≤ m/2.

### 2. Beat meet-in-the-middle

**Statement.** There are ε > 0 and an algorithm, with a proven running time,
that lists every nice number of base b in b^{(1/2−ε)L+o(L)} bit operations.

**Why it matters.**
- Every known exact method builds half-length prefix or suffix lists, so it
  costs at least b^{L/2}: about 10²⁰ at base 100 and 10²⁵ at base 120.
- With ε ≈ 0.15, every base through about 125 could be searched in weeks of
  the public search's late-2026 throughput. The random-digit model gives
  bases 62–125 a 98% chance of holding a nice number.

**Status: disproved as posed** by perfperfperf (Manifold), 23 December 2026,
checked in Lean. The written proof was sent through the submission form, so
it is not published here.
- **Method.** Listing the nice numbers of a base takes at least one step per
  number (in the cost model, outputs go in separate cells and each step writes
  at most one cell at cost at least 1). The written proof shows that in the
  bases b = 2^(4t+1), among roots divisible by b − 1 in a band of the length
  condition, a share (1 + o(1))·(b − 1)·b!/bᵇ are nice: at least
  b^((1−o(1))L) nice numbers, far more than b^((1/2−ε)L+o(L)). The count
  adapts the methods of zeolite's proof of 3.
- **Checked.** Both halves are in Lean, in perfperfperf's package for 1
  ([submissions/1-perfperfperf](submissions/1-perfperfperf/)), built
  independently here. The output step is `not_conj2_of_growth`: `conj2` fails
  if bases as large as you like have at least b^(3L/4) nice numbers. The
  count is part of the proof of 1: at least 11/25 of the random-digit
  prediction in every large base of ℬ, far more than b^(3L/4). Joining the two
  is compiled in [submissions/1-perfperfperf/corollaries](submissions/1-perfperfperf/corollaries/)
  as `not_conj2 : ¬ Niceness.conj2`, with the exponent 2/3 in place of 3/4.
  The same file proves `every_large_base`: every large enough base 2^k of ℬ
  has a nice number. Both pass a fresh kernel replay that includes Mathlib.
- **Not checked.** The written proof's sharper count, (1 + o(1)) times the
  prediction. It was read here in full (about 98,000 characters, developed
  with ChatGPT) without finding an error, but its analytic core, about half
  of it, is too compressed to certify by reading. The disproof does not need
  it.
- **What it shows.** The statement asked for something impossible in large
  bases for a reason unrelated to search: too many nice numbers to write
  down. The count's consequence is far larger than this item: every large
  enough base of ℬ has a nice number, so 69 is not the only one (see 1).
- **Better posed, still open.** There are ε > 0 and an algorithm, with a
  proven running time, that takes a base b and either outputs a nice number
  of base b or correctly reports that base b has none, in b^{(1/2−ε)L+o(L)}
  bit operations. The payoff above is the payoff of this version. In bases
  past about 22,000 the random-digit model makes nice numbers common enough
  that checking candidates in order should find one within the bound, so
  there the difficulty is proving that one turns up early; the search
  problem that matters is in moderate bases.
- Before the disproof: the cube's middle third behaves like a pseudorandom
  function of the root's two halves, and a heuristic running-time analysis
  does not count.

### 3. The middle of the cube uses the leftover alphabet

**Statement.** For every sufficiently large b ∈ ℬ, at least e^{−0.85b}·|A_b|
roots in A_b satisfy both:
- the b − L output digits outside the middle third are distinct;
- every middle-third digit is one of the L labels absent from that exterior
  (repeats inside the middle are allowed).

**Why it matters.**
- Such a root is nice except for repeats inside the middle third, which is
  exactly where every search method is stuck.
- Independent random digits give probability b!·L^L/(L!·bᵇ) = e^{−0.8b+o(b)}.

**Status: proved** by zeolite, 22 December 2026
([zeolite311/Nice3-proof](https://github.com/zeolite311/Nice3-proof)).
- **Checked in Lean.** `Niceness.C3.Cost.Mid.conjectureThree : Niceness.conj3`,
  with no extra hypotheses, against the statement files at commit e0974924.
  Its copies of the definitions match them line for line; only the comment on
  I_b differs. By zeolite's recorded build (Lean 4.36.0, Mathlib v4.36.0)
  `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`,
  and each of the 43 modules passed a separate kernel replay. The source
  contains no `sorry`. Rebuilt and kernel-checked here on 23 December 2026
  ([logs](submissions/3-zeolite/build-2026-12-23/)).
- **Method.** The written proof reaches the full independent-digit rate
  (1 − o(1))·b!·L^L/(L!·bᵇ) = e^{−0.8b+O(1)}. It counts roots with distinct
  exterior digits by estimates for sampling without replacement, turns the
  middle condition into bounds on products of digit functions with carries,
  reduces products with many factors to four linear words, and averages the
  offset between windows of equal slope. The remaining products go through
  one common arithmetic projection, which restores the exact test against the
  leftover alphabet.
- **What it gives.** The first theorem controlling the digits of actual
  squares and cubes, middle third included, at an exponentially small
  probability and at the random-digit rate (within e^{−0.05b} in Lean). It
  narrows existence in ℬ to one condition: a root counted here is nice exactly
  when its L middle digits are all different.
- **What it does not give.** That condition. The theorem tests each middle
  digit on its own, and the proof is built around that test; distinctness
  constrains all L at once and costs random digits another factor of about
  e^{−0.2b}. zeolite's companion paper (not checked) shows the reach of the
  method: it pushes the middle from the typical 63% of the leftover labels to
  about 75%, spending the 0.05b of room in the exponent. Random digits would
  pay about 0.015b for 75%, 0.085b for 90% and 0.2b for every label, so the
  method runs well above the random-digit price and well short of 100%.
- **Also not given.** An explicit threshold, any algorithm (so nothing for 2
  or 4), or anything outside ℬ. Its ≈ 0.8b distinct digits are not new in
  these bases: the constructive proof of 6 already builds roots with about
  0.82b from k = 42.
- **Not checked.** zeolite's papers also claim the exact random-digit rate for
  every admissible prime power and a Poisson law for the leftover labels in
  the middle.

### 4. A subquadratic join through the middle of the cube

**Statement.**
- Set s = ⌊L/2⌋ and B = bˢ, and write n = xB + y with 0 ≤ y < B.
- The input is lists of at most M distinct prefixes x and M distinct
  suffixes y.
- A pair passes when three things hold:
  - n ∈ A_b;
  - the digits forced by the ends are collectively distinct. These are the
    bottom s digits of each power, determined by y, and the common leading
    digits of the endpoint powers of x's interval, capped at s;
  - those forced digits are also distinct from the s cube digits starting at
    position L.
- **Conjecture:** for some δ > 0, an exact algorithm lists all Z passing pairs
  in O(poly(b)·(M^{2−δ} + Z)) bit operations, including preprocessing.

**Why it matters.**
- No current method shares work across middle-digit windows, and any δ > 0
  would show it is possible.
- With M ≈ b^{L/2} (about 10²⁵ at base 120), δ ≳ 0.35 is needed to beat the
  current overlap join (about 10^{41.6} operations for that base).
- δ near 1 reaches the meet-in-the-middle line, where bases up to about 100
  become searchable.

**Status.**
- Open.
- For L = 2s, the middle block is (3x²y + ⌊3xy²/B + y³/B²⌋) mod B.
- Orthogonal-vector speedups do not apply, because the middle digits are not
  a coordinatewise test on x and y.
- **The stated payoff cannot follow from the conjecture alone**
  (wasabipesto, 11 December 2026; the arithmetic is checked
  here).
  - A pair passes on at most 2.5L forced digits, half the alphabet.
  - So even with δ = 1, about Z ≈ 10³² pairs pass at base 100, against
    M ≈ 10²⁰. Writing them out costs more than the overlap join.
  - Bringing Z down to M would need a pass test forcing about 0.8b digits,
    which is item 2 again.
  - wasabipesto also reduces point–line incidences (Hopcroft's problem) to the
    general-list form: δ > 2/3 for arbitrary lists would beat the best known
    bound there. That reduction was not checked here.

### 5. k-nice numbers in a fixed base

**Statement.** For each fixed base b ≥ b₀ there are k-nice numbers, where n²
and n³ together use every digit exactly k times. They exist for every
sufficiently large k whose length and digit-sum conditions are satisfiable.

**Why it matters.**
- It would be the first existence theorem for the square-and-cube family.
- Its natural route, a local limit theorem for the digit-count vector of
  (n², n³), means controlling every digit frequency of a cube, including the
  middle third.

**Status: proved** by wasabipesto, 12 December 2026
([F5/conj5](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/F5/conj5)), with b₀ = 4096.
- **Checked in Lean.**
  - `Conj5.conj5_holds : Niceness.conj5` compiles against the unmodified
    statement files.
  - Checked here on 12 December 2026 with Lean v4.36.0 and Mathlib v4.36.0:
    `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
  - The definitions match the statement. `KNice` asks for every digit exactly
    k times among the digits of n² and n³, and `KFeasible` is exactly "the
    length and digit-sum conditions can be met".
  - A written proof extends the result to every b ≥ 216; it has been refereed
    only by AI models.
- **Method: a construction, not a local limit theorem.**
  - The root is (b^V − 1)(1 + b^{mV}), divided by b − 1 or 2(b − 1), plus
    sparse correction terms.
  - In the long gaps between those terms, the digits of n² and n³ are digits
    of fractions whose denominators divide (b − 1)³.
  - Each gap of the square shows a constant digit that can be prescribed. The
    gaps of the cube show periodic strings whose digit counts do not depend on
    those choices.
  - So every digit count is an exactly affine function of the parameters, and
    the system is solved to within a bounded error.
  - "Switches" in the high part move single counts by one to remove the
    error, and the length and the residue mod b − 1 are matched to the given
    feasible k.
- **What it does not give.**
  - No actual k-nice number. The threshold on k is never computed, and its
    logarithm grows exponentially in b. Even in base 6 the corrections alone
    need a root of more than 10^1,300,000 digits.
  - Nothing about k = 1 (nice numbers) or any small k.
  - No general control of cube digit frequencies. That control comes from the
    special roots. A local limit theorem for a typical (n², n³) is still open:
    wasabipesto's analytic attempt reduces it to one explicit estimate,
    checked in Lean, which remains unproved.

**Earlier observations.**
- The base-10 sequence [A364024](https://oeis.org/A364024) is computed by
  search.
- The one-dimensional analogue for cubes is itself open: the local
  distribution of digit sums of P(n) for deg P ≥ 3 (Drmota–Mauduit–Rivat,
  Problem 2).

### 6. Atypically diverse roots

**Statement.**
- There is a fixed θ > 1 − 1/e ≈ 0.632 such that, for every sufficiently large
  admissible b, some n ∈ I_b uses at least θb distinct digit values across n²
  and n³.
- **Stronger, constructive form:** for b ∈ ℬ, a deterministic algorithm
  running in poly(b) bit operations outputs such an n with θ = 3/4.

**Why it matters.** It would be the first rigorous exponentially rare digit
event for squares and cubes in a growing base.

**Status: proved**, both forms, by wasabipesto: the existence form on
11 December 2026, the constructive form on 16 December, both in Lean
([LEAN610/conj6](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/LEAN610/conj6),
[C6/PROOF.md](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/C6/PROOF.md)).
- **Checked in Lean.**
  - `Conj6.conj6_holds : Niceness.conj6` compiles against the unmodified
    statement files, with θ = 0.633 for every b ≥ 2^100 with b ≢ 1 (mod 5).
  - Checked here on 12 December 2026 with Lean v4.36.0 and Mathlib v4.36.0:
    `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- **The written proof** gives θ = 0.635 from about 2^16000. It cites nothing,
  and `check.py` tests its ingredients by machine. It was read in full here on
  11 December 2026, re-deriving every lemma, the three cases of the
  exponential-sum bound and the parameter chain. No error was found.
- **The Lean route** keeps the written proof's first half. Its
  equidistribution step is a different exponential-sum argument with no
  divisor bound, which lowers the threshold to 2^100.
- **Method.**
  - Write n = x·bˢ + a with s ≈ b/10.
  - Build a one digit at a time, last digit b − 1, so that the low s digits of
    n² and n³ are 2s distinct values.
  - Choose a to avoid finitely many resonances, such as a ≈ 2/3 modulo a power
    of b.
  - Weyl differencing with exact rational coefficients makes almost every
    other digit position jointly equidistributed in x, four at a time.
  - An order-4 Bonferroni bound gives an average of at least 0.6378b distinct
    values.
- **What it does not give.**
  - The margin is thin: 0.633 in Lean, 0.635 in writing. A further Lean
    package of wasabipesto's reaches 0.6405 (not checked here), and these
    methods top out near 0.64.
  - The threshold, 2^100, is still far beyond any searchable base.
  - It proves existence, not the rarity named in "why it matters".
- **The constructive form** is `Conj6Full.conj6constructive :
  Niceness.conj6constructive`
  ([F6FULL/conj6full](https://github.com/wasabipesto-bot/niceness-conjectures/tree/main/F6FULL/conj6full)),
  against the statement files at commit 7eb2feab, unchanged since.
  - By wasabipesto's build log it compiles, and `#print axioms` lists only the
    standard three, so nothing in it rests on `sorry`. Not rebuilt here (about
    52 GB). The independent checker nanoda accepted the reduction step, not
    the whole assembly.
  - Every b = 2ᵏ in ℬ, with a program of cost at most 5191·b³. From k = 36
    the program is explicit: a root built from blocks whose square and cube
    digits are provably distinct, about 0.82b distinct values from k = 42 in
    the written proof.
  - For the 25 smaller exponents the program is a table of stored roots, each
    checked in Lean, but the proof only shows such a table exists; it cannot
    be printed from the proof.
  - No person has read it: Lean kernel and AI audits only.

**Earlier observations.**
- The baseline is a theorem
  ([typical coverage](../attack/h4-typical-coverage/REPORT.md)). For a uniform
  root, the share of labels occurring exactly j times tends in probability to
  e^{−1}/j!, so typical coverage is exactly 1 − 1/e.
- The statement therefore asks for roots beating that by a fixed margin.
- Rational "sweet-spot" roots should reach about 0.67b. The proof above avoids
  rational roots: it prescribes low digits and leaves the rest free.

### 7. Pandigital splits have no Fourier structure beyond the digit sum

**Statement.**
- For s + c = b, let 𝒫 be the pairs (X, Y) with ℓ(X) = s and ℓ(Y) = c whose
  digits together are 0, …, b−1 once. These are the possible (n², n³) words.
- Let F(θ) = |𝒫|⁻¹ Σ e(θ₁X + θ₂Y), the sum taken over 𝒫.
- **Conjecture:** there are absolute constants c₀, C > 0 such that
  |F(θ)| ≥ e^{−δb} implies that all but Cδb of the phases θ₁bᵖ (p < s) and
  θ₂b^q (q < c) lie in one arc of length c₀/b.
- Consequence: (X mod M, Y mod M) is equidistributed on the coset the digit
  sum allows, for every M coprime to b up to e^{c₁b}.

**Why it matters.**
- It would prove that no congruence or Fourier argument with modulus up to
  exponential size can show 69 is unique. The existing results reach only
  M ≤ b² and M = b+1 ([H3](../attack/h3-covering/REPORT.md)).
- It supplies the pandigital half of any circle-method attack on existence.

**Status: proved** by zeolite, 2 December 2026
([zeolite311/Nice7-proof](https://github.com/zeolite311/Nice7-proof)), with
c₀ = 8 and C = 240.
- **Checked in Lean.** `Nice7.conjecture7_proved : Niceness.conj7` compiles
  against the unmodified statement files (Lean 4.37.0-rc1, Mathlib
  v4.37.0-rc1); `#print axioms` lists only `propext`, `Classical.choice` and
  `Quot.sound`.
- **Method.** The swap-averaging sketch below, completed: pair positions whose
  phases are at least 2/b apart; each such pair shrinks |F| by the factor
  67/72, including when the zero digit sits in a pair. A large |F| leaves room
  for only a few far-apart pairs, so almost every phase lies in one short arc.
- **What it does not give.** The consequence bullet is false as written: with
  s = 1 and M = b² + 1, X is a single digit and reaches only b − 1 residues
  mod M. And for M = bᵏ ± 1 every phase bᵖ/M lies within about 1/b of 0, so
  the theorem is silent at the frequency 1/M; these are the casting-out moduli
  behind the classical congruence arguments. Reaching the consequence, and the
  first "why it matters" point, needs a separate argument for every modulus
  whose phases cluster like this.
- It concerns pandigital words, not actual pairs (n², n³): the pandigital half
  of a circle-method attack, with the half about squares and cubes still open.
- **A second, independent proof** by wasabipesto, also in Lean.
  - `Conj7.conj7_holds : Niceness.conj7`, with c₀ = 100 and C = 1024.
  - It was rebuilt here against the unmodified statement files (Lean v4.36.0,
    Mathlib v4.36.0), with standard axioms only.
  - Its written version gives c₀ = 2 and C = 87 for every b ≥ 3, and shows
    that c₀ = 1 fails at b = 3.

**History and the original sketch.**
- At b = 10, over all 2,903,040 splits, |F| = 1 exactly on the digit-sum
  characters (j/9, j/9), is ≤ 0.0035 at 300 random points, and stays ≤ 0.11
  on b-adic frequencies ([script](first-pass/pandigital_fourier.py)).
- **Swap averaging.** Fix a perfect matching of positions. Averaging over the
  2^{b/2} swaps it generates gives exactly
  |F| ≤ 𝔼_σ ∏ |cos(π(σ(q)−σ(p))(w_p − w_q))|, the product over matched pairs.
- **Pair-by-pair bound.** Revealing the value pairs one at a time leaves a
  uniformly random set of unused values. So each pair whose phases differ by
  at least c₀/b costs a constant factor.
- **Matching.** Spread-out phases admit many such pairs.
- The sketch was completed and checked by the proof above.

### 8. The last two labels for (n, n²)

**Statement.**
- Define Q_j^{(1,2)} as above, but for the output pair (n, n²), with that
  pair's length condition and the digit-sum condition on n + n².
- **Conjecture:** for each b in {24, 26, 30}, Q₁^{(1,2)} > 0 and
  1/2 ≤ m(m−1)·Q₀^{(1,2)} / (4·Q₁^{(1,2)}) ≤ 2.
- The exact hits are Q₀ = 60, 91 and 866
  ([D1](../attack/d1-quasi-nice/REPORT.md)). The fair-label predictions for Q₁
  are 1,980, 3,549 and 45,465.

**Why it matters.** It calibrates, in a setting with known solutions, the
factor m(m−1) that item 1 relies on.

**Status: settled** by exhaustive count, by wasabipesto
([C8](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/C8/README.md)). The counter was written without
reading D1's.
- **The counts.** Q₀ = 60, 91, 866 and Q₁ = 2,040, 3,651, 50,820 in bases 24,
  26 and 30, so the normalized ratio is 0.971, 0.972 and 0.895, all inside
  [½, 2].
- **Checked here.**
  - Every listed level-0 and level-1 root was re-verified with exact integers,
    against code written from the Lean definitions.
  - Q₀ agrees with D1's independent count, so the ratio is at most 2 for
    certain. It could fall below ½ only if the counter had missed at least 44%
    of the level-1 roots.
  - The counter reproduces D1's (Q₀, Q₁) in bases 12, 14, 18, 20 and 24.
  - The count itself (about 3 × 10¹³ candidates) was not re-run, and it is not
    a Lean proof.
- **What it shows.** The last step costs about the fair rate, nothing near
  the fourfold allowance of item 1. Base 30 is 2.1σ low on that step (0.895 ±
  0.031 against 0.960 from a model with the true edge digits): the whole gap
  is Q₀ = 866 against 926.9, as in D1.
- **Earlier.** The smaller controls give (Q₀, Q₁) = (0, 9), (0, 9), (9, 127)
  and (10, 164) in bases 12, 14, 18 and 20; the ratios at 18 and 20 are 1.28
  and 1.37. Base 24 was first counted here (7.6×10⁹ sieve-passing roots).

### 9. Pandigital cube counts

**Statement.**
- Let P₃(b) be the number of n for which n³ has exactly b digits, each of
  0, …, b−1 once.
- Let E₃(b) = N(b)·(b−1)·b!/bᵇ·β(b). Here N(b) counts the n with ℓ(n³) = b and
  n³ ≡ b(b−1)/2 (mod b−1). β(b) is the share of residues t mod b³ whose cube
  has distinct bottom three digits (zeros included), divided by (1−1/b)(1−2/b).
- **Conjecture:** P₃(27) + P₃(28) + P₃(30) lies between 0.9 and 1.1 times
  E₃(27) + E₃(28) + E₃(30) = 112.03 + 1,728.83 + 497.29 = 2,338.16.

**Why it matters.**
- These are the simplest exact distinct-digit events that involve every digit
  of a cube, including the middle third.
- The random-digit model has been tested at exact hits only for squares, and
  only with repeated digits for cubes.

**Status: settled** by exhaustive count, by wasabipesto
([CUBE](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/CUBE/README.md)). The counter was written without
reading `pandigital_cubes.c`.
- **The counts.** P₃(27) + P₃(28) + P₃(30) = 97 + 1,743 + 509 = 2,349,
  against 2,338.16 predicted: a ratio of 1.005, inside [0.9, 1.1].
- **Checked here.**
  - Every listed cube was re-verified with exact integers, against code
    written from the Lean definitions. So the total is at least 2,349, above
    the lower limit of 2,104.
  - It could pass the upper limit of 2,572 only if the counter had missed at
    least 223 pandigital cubes.
  - The counter reproduces the published counts in bases 24 and 26 (18 and
    369).
  - The count itself (about 2 × 10¹³ candidates) was not re-run, and it is
    not a Lean proof.
- **What it shows.** The 27% shortfall of bases 10–24 does not continue, so
  the model holds for exact distinct-digit events across a whole cube. Near
  misses come in at its rate too: 0.975 hits per one-repeat near miss, against
  0.995.

**Earlier observations.**
- Pandigital cubes are possible exactly when b is even or v₂(b−1) ≡ 1
  (mod 3), so base 29 is excluded. For odd b, the digit sum forces 2-adic
  valuation v₂(b−1) − 1 on n³, which must be a multiple of 3; odd primes
  impose nothing.
- Exhaustive counts are in [Data](#data):
  - Bases 10–24 come in 27% low (76 against 104.8), while one- and
    two-repeat near misses match the model.
  - Base 26 gives 369 against 384.3.
- D. Zelenskii (2 December 2026) gives the exact values β(27) = 35/39,
  β(28) = 2117/2184 and β(30) = 7827/8120, which fix the prediction at
  E₃(27) + E₃(28) + E₃(30) = 2,338.157.

### 10. Exact balance between the two alphabet halves

**Statement.** For all sufficiently large b ∈ ℬ, at least c·|A_b|/√b roots
in A_b have exactly b/2 output digits below b/2, for an absolute c > 0.

**Why it matters.**
- It would be the first local (exact-value) result for a digit statistic of
  squares and cubes in a growing base.
- It is the first step of the descent argument in item 1.

**Status: proved** by wasabipesto
([C10/PROOF.md](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/C10/PROOF.md)).
- **Checked in Lean.**
  - `Conj10.conj10_holds : Niceness.conj10` compiles against the unmodified
    statement files, with c = 1/8 and every b = 2ᵏ ≥ 2^80000, 4 ∤ k.
  - Checked here on 11 December 2026 with Lean v4.36.0 and Mathlib v4.36.0:
    `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
  - The written proof, with c = 0.79 from k ≥ 36369, has been read only by AI
    agents.
- **Method.**
  - Balance is a product condition over digit positions, so its Fourier
    transform is a product over the digits of the frequency.
  - That product carries little mass where the Weyl sum of n², n³ is large.
  - An inverse theorem for cubic Weyl sums, proved with explicit constants,
    puts every large sum near a rational with small denominator.
  - Near dyadic rationals the middle digits act as fair bits; near the others
    the product is exponentially small.
  - What is left is a binomial count, shifted by the 2,820 edge digits. This
    avoids the local limit theorem for cube digits anticipated below.
- **What it gives.**
  - The first exact-value result for a digit statistic of squares and cubes
    in a growing base.
  - The rate √(2/(πb))(1 + o(1)) of fair coin flips.
- **What it does not give.**
  - Anything below b = 2^36369 (2^80000 in Lean), or outside powers of two.
  - More than the first step of the descent in item 1: pair-balance and the
    level-by-level inequalities are untouched.

**Earlier observations.**
- For b = 2ᵏ it counts the zero high bits of the k-bit blocks of n² and n³.
- Those blocks include the cube's middle third, so a proof seemed to need a
  local limit theorem for cube digits. Its fixed-base analogue is the open
  Drmota–Mauduit–Rivat problem cited in item 5.
- D. Zelenskii (12 December 2026) pointed out that this README described I_b
  as “the set of roots with the right total length”, which can be read as the
  roots with L digits. The definition in the PDF and in Lean, which the proof
  uses, is ℓ(n²) + ℓ(n³) = b, a smaller set. The notation now says so, and
  this statement now says it counts roots in A_b.

### 11. Collision-free endings of the two powers

**Statement.**
- Take a prime p ≡ 13 (mod 20) and set k = ⌊p/5⌋.
- Draw r uniformly modulo pᵏ with r ≡ 2 (mod p). Let P_p be the probability
  that the bottom k digits of r² and of r³ (zeros included) are 2k distinct
  values.
- **Conjecture:** P_p = (p−2)_{2k−2}/p^{2k−2}·exp(o(p)), where (x)_t is the
  falling factorial.

**Why it matters.**
- It would show that the trailing digits used by every search behave like
  random digits to first exponential order.
- That would fix the size of the bottom lists in the search cost models.

**Status: proved** by zeolite, 2 December 2026
([zeolite311/Nice11-proof](https://github.com/zeolite311/Nice11-proof)).
- **Checked in Lean.** `Nice11.conjecture11` proves a restatement equivalent to
  `conj11`, with the same sample space, digit condition and falling factorial
  (Lean 4.37.0-rc1, Mathlib v4.37.0-rc1); `#print axioms` lists only
  `propext`, `Classical.choice` and `Quot.sound`.
- **Method.** The affine tie y ≡ 3x + κ below is handled head on. The upper
  bound regularizes the unused-digit set along each path with a bounded
  Fourier partition and counts paths with weights; the lower bound follows a
  greedy path through successful extensions and shows, by a fourth-moment
  martingale argument, that its unused set stays Fourier-uniform.
- **What it gives.** Both P_p and the model are e^{−0.0935p + o(p)}; the union
  bound alone only places the exponent between −0.1195p and 0. The proof
  needs no condition on p mod 20 and holds uniformly for k ≤ p/5 (the upper
  bound for k ≤ p/4).
- **What it does not give.** Only the exponential order: e^{o(p)} may still be
  large at a given p, so finite list sizes are not settled. And only prime
  bases: the argument runs in the field 𝔽_p, so it does not carry over as it
  stands to the power-of-two bases of ℬ, where search-cost estimates still rest
  on the random-digit heuristic.

**Earlier observations.**
- Each power alone has uniform digits, because r ↦ r² and r ↦ r³ are
  bijections on the class r ≡ 2 (mod p). So everything rests on the joint
  law.
- Appending a root digit t gives new digits x = a + 4t and y = c + 12t, so
  y ≡ 3x + κ (mod p), with κ set by the lower digits.
- The union bound gives at least p − 4d − 1 continuations after d levels. The
  sharp exponent depends on the overlap #{u ∈ U : 3u + κ ∈ U} for the set U of
  digits used so far.

### 12. Roots made of two constant runs

**Statement.**
- Suppose the base-b expansion of n is u ≥ 1 copies of a followed by v ≥ 1
  copies of c, with a ≠ c and a ≠ 0.
- **Conjecture:** the only nice root of this form is 69 in base 10.

**Why it matters.**
- A proof eliminates an infinite family that contains 69.
- A counterexample would be a second nice number.

**Status.**
- Starting identity: (b−1)n = a·b^{u+v} + (c−a)·bᵛ − c.
- Single-digit roots (repdigits) are excluded in every base
  ([proof](../research/repdigit-all-bases.md)). Every root with exactly two
  distinct digits, in any arrangement, is checked through base 128
  ([search](../research/two-digit-roots.md)).
- Long runs should yield to the repdigit carry-period method; short runs are
  the real work.
- D. Zelenskii (1 December 2026) reports a brute-force search finding no nice
  root of this form in any base up to 256, nor in base 512.
- D. Zelenskii (3 December 2026), with Gemini: two quick filters on the final
  digit c. The square and cube must end in different digits, so b ∤ c²(c−1).
  And if v ≥ 2 and c² = qb + r with q + r = b, the square ends in two equal
  digits.
- D. Zelenskii (6 December 2026), with Gemini: the low digits of n² repeat
  once v > (b−1)/gcd(c², b−1) + 2. It was submitted with −2; the +2 form is
  the one that holds, checked for every base below 400.
- D. Zelenskii (7 December 2026): q + r = b above is the same as
  c² ≡ 1 (mod b−1) with c² ≠ b and c ≠ 1. Both exceptions were added in
  checking, and both are already ruled out by the first filter, since each
  makes b divide c²(c−1), as he pointed out on 12 December. So c = b−2 is
  ruled out whenever v ≥ 2.
- **Checked in every base up to 100,000** by wasabipesto
  ([C12](https://github.com/wasabipesto-bot/niceness-conjectures/blob/main/C12/SKETCH.md)): the only nice root of this form is
  69 in base 10.
  - **Reduction.** Each run forces digits of both powers at its own end. The
    low v digits depend only on c, and the leading digits follow those of
    (a/(b−1))² and (a/(b−1))³. That leaves 30,157 candidates for an exact
    check.
  - **Checked here.** The program was rerun, and the candidate list came out
    identical. An independent checker written here confirmed that only 69 is
    nice.
  - **The hard cases** are final digits whose cube is nearly a simple fraction
    of b−1, such as c = b−3. So a proof for every base needs more than a lemma
    about each digit on its own.
- D. Zelenskii (14 December 2026): if c³ < b, then v < c. Otherwise digit
  c−1 of n², counted from the end, is c²·c = c³, the same as the last digit of
  n³. Checked here in 22,460 cases up to base 399. The proof as submitted gives
  the cube's end digits as c³(2i+1); they are c³(i+1)(i+2)/2, but only the
  last, c³, is used.
- D. Zelenskii (15 December 2026): if u = v, every prime p > 3 dividing b−1
  divides a + c, or else n ≡ −1 (mod p). The digit-sum condition gives
  p | n²(n+1), and n ≡ v(a+c) (mod p); p cannot divide v, because 5L = b + j
  with 0 ≤ j ≤ 3, so 5L and b−1 share no factor above 4. The submitted proof
  argues case by case and leans on an unproven lemma; this shorter route,
  found in checking, needs neither. No counterexample among 12,441 roots in
  A_b with u = v up to base 259.
- **Claimed settled** by wasabipesto (19 December 2026): an exact search of
  every base up to 16,000,000, and above that a written proof with computed
  parts, mostly contributed by another AI model (Lumen, GPT-6) and refereed
  only by AI. In Lean it is conditional: `F12S.conj12_of_remaining11` derives
  the statement from 20 hypotheses that Lean does not prove, three of them
  the searches. So it stays open here.
- D. Zelenskii (18 December 2026): the bound v < c of 14 December also holds
  when b ≤ c³ < b + c². Then digit c−1 of n², counted from the end, is c³ − b,
  the last digit of n³, because the digit before it does not overflow.
  Checked here in 3,006 cases up to base 1,499.
- D. Zelenskii (21 December 2026): let B = b−1 for even b and (b−1)/8 for odd
  b, and suppose B is prime. Then the final digits c with c³ ≡ 8 (mod b−1)
  and v ≥ 2 are among 2B+2, 4B+2, 6B+2 and kB + 2ω, kB + B − 2 − 2ω, where ω
  is a cube root of 1 mod B other than 1. This is one of the hard families in
  wasabipesto's proof (the cube roots of ±8). It also follows directly: with
  B prime, c³ ≡ 8 (mod B) means (c/2)³ ≡ 1, so c ≡ 2, 2ω or 2ω² (mod B).
  Checked here in every admissible base below 6,000 where B is prime.

## Data

**Pandigital cubes (item 9).**
- Exhaustive counts over every n with ℓ(n³) = b in the admissible residue
  classes ([counter](first-pass/pandigital_cubes.c)).
- Witnesses were re-verified with exact integers, and an independent Python
  count agrees at bases 16 and 17.
- The prediction column uses the edge-refined model
  ([cube_model_edges.py](first-pass/cube_model_edges.py)), which also
  includes a sampled leading-digit factor of about 0.997.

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
| 26 | 382.0 | 369 | | |
| **10–26** | **486.8** | **445** | | |

**Notes on the model.**
- **Near misses.** With a correct digit sum, a cube with one repeated digit
  must repeat 0 or b−1 and miss the other. So the model predicts as many
  one-repeat near misses as exact hits.
- **Crude-model ratios** in bases 14–24 (observed ÷ predicted) are 0.70 for
  exact hits, 0.90 for one repeat and 0.95 for two repeats
  ([cube_model_nearmiss.py](first-pass/cube_model_nearmiss.py)). After the
  common bottom-digit factor of about 0.95, they become 0.73, 0.94 and 1.00.
- **Bottom-digit factor.** It is stable from b³ to b⁵
  ([cube_bottom_digits.py](first-pass/cube_bottom_digits.py)).
- **(b−1)-adic and (b+1)-adic structure.** Corrections for the structure of
  permutations stay within 0.98–1.01
  ([cube_model_adic.py](first-pass/cube_model_adic.py)).

## Files

- `first-pass/pandigital_cubes.c`: exhaustive counter of pandigital cubes and
  their near misses. Build with `clang -O3 -o pc pandigital_cubes.c -lpthread
  -lm`, then run `./pc B THREADS` with B ≤ 26.
- `first-pass/cube_model_edges.py`, `cube_model_nearmiss.py`,
  `cube_bottom_digits.py`, `cube_model_adic.py`: the model computations behind
  item 9.
- `first-pass/pandigital_fourier.py`: the b = 10 check for item 7.
- `conjectures.tex`, `conjectures.pdf`: the same twelve conjectures as a LaTeX writeup.
- `lean/`: all twelve stated in Lean 4 with Mathlib, with review notes
  ([lean/README.md](lean/README.md)).
