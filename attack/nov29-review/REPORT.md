# November 29, 2026: status check and a fresh attempt

## Verdict

**No second nice number was found, and nothing was proved either way.** This
session re-derived the problem from scratch, looked for constructions and
search methods the earlier work had not tried, and checked the public search.
Every new idea reduced to a case the repository had already closed, for
reasons stated below. The picture in [PROGRESS.md](../../PROGRESS.md) stands:

- uniqueness is almost certainly false, so it cannot be proved;
- existence needs digit-distribution theorems far beyond current mathematics;
- an explicit example needs a search method that certifies the middle third
  of the cube, and none is known.

What changed since September is the public search, which is now about 5,000
times faster and has finished every base through 60.

## 1. Status on 2026-11-29 (public data)

Snapshots are in `results/`; queries are listed under Sources.

- **No second nice number.** The public notable-numbers table has exactly one
  entry with niceness 1: 69 in base 10. The next best are 44 of 45 digits in
  base 45 and 39 of 40 in base 40 (`public-top-niceness-2026-11-29.json`).
- **Coverage** (`public-bases-2026-11-29.json`):

  | Bases | Nice-only mode | Detailed mode |
  |---|---|---|
  | through 49 | complete | complete |
  | 50 | complete | 63% |
  | 52, 53, 54, 57, 58, 60 | complete | not run |
  | 62 | 47.9% (4.57×10²¹ of 9.54×10²¹) | not run |

  Bases 51, 55, 56, 59, 61 and 63 are excluded by the length and digit-sum
  rules. In September the frontier was 12% of base 57.
- **Rate.** Nice-only searching averaged 2.7×10²⁰ candidates a day over
  November 24–28 (`public-search-rate-2026-11-29.json`), against the 5×10¹⁶ a
  day assumed in `critique/results/reachability.json` on September 26.
- **Remaining odds** (`odds.py`, output in `results/odds.txt`). Expected
  counts are the unchanged model of `critique/scripts/reachability.py`. Days
  assume today's rate and today's cost per candidate, which slightly
  overstates the time at larger bases.

  | Searched through | Days from now | Chance of a nice number in the unsearched part |
  |---:|---:|---:|
  | 62 | ~18 | 0.02% |
  | 64 | ~160 | 0.11% |
  | 65 | ~3 years | 0.14% |
  | 70 | ~600 years | 0.35% |
  | 100 | 10¹⁹·⁵ | 13% |
  | 118 | 10²⁸ | 62% |

  The faster client moved the frontier from base 57 to base 62. Cost keeps
  growing by about 0.4 orders of magnitude per unit of base, so each further
  admissible base takes 3–10 times longer than the one before.
- **Client soundness.** The client's changelog records one fixed bug that
  could skip nice numbers in nice-only mode: an unsound MSD×LSD cross-check in
  some CPU clients before v3.3.0, whose submissions "may be annulled while we
  re-check results". It does not say whether every affected range was
  re-searched. Bases 15, 19, 23 and other bases ≡ 3 (mod 4) also appear in
  the public table; they are searched for statistics but cannot hold a nice
  number. The model puts 0.003 expected nice numbers in bases 49–54, so
  even a gap there would matter little.

## 2. Ideas tried in this session

None survived. They are recorded so they are not repeated.

### 2a. Polynomial relations between n² and n³ ("complement roots")

If θ³ + θ² = 1 and n is near θ·b^L, then n³ + b^L·n² is near b^{3L}. So the
top digits of n³ are the (b−1)-complements of the top digits of n², and no
digit of the square's top block can reappear in the cube's top block unless
the square's top block contains a complementary pair. A b-adic root φ of
x³ + x² + 1 does the same for the bottom digits (n³ ≡ −1 − n² mod b^K).

**Why it fails.** n³ + b^L n² − b^{3L} = (3θ² + 2θ)·b^{2L}·(n − θb^L) + O(b^L).
So the relation holds to exactly as many digits as n shares with θ·b^L, and
that is one fixed prefix. The b-adic version is one fixed suffix per root.
The construction selects single candidates, not a family. Any prefix with
distinct certified digits already passes the top-edge filter, so the
complementary one has no advantage. The same holds for any relation
n³ + αn² + βn + γ ≈ 0 with power-of-b coefficients: its precision is the
length of the prefix or suffix it pins.

### 2b. Rational roots with different denominators at the two ends

Take n with its top half from the real expansion of c/q′ and its bottom half
from the b-adic expansion of −r/q. The windows this forces are exactly the
edge windows, which ordinary filtering already controls. The middle windows
mix both denominators and are unstructured.

A sharpening of the "√b against ∛b" tension in
[p1-structure](../p1-structure/REPORT.md): **real-type and b-adic-type
windows draw from the same digit values.** In the periodic part of the
b-adic expansion of a non-integer x/Q (Q coprime to b), each digit d comes
with a numerator σ in [1, Q−1] such that dQ + σ = kb, so d = ⌊kb/Q⌋ with
1 ≤ k ≤ Q−1. The real expansion uses the same set {⌊kb/Q⌋}. (An integer
value gives a constant run of 0 or b−1 instead, which repeats a digit
anyway.) Checked numerically for all 27,000 coprime pairs (b, Q) with
10 ≤ b < 300 and 2 ≤ Q ≤ b, with six random numerators each; no exception.

- Away from window boundaries, every digit of n² for a root N/q lies in a set
  of q² values, however many blocks N has.
- A repeat-free square of about 2b/5 digits therefore needs q² ≳ 2b/5.
- Forcing the cube's digits distinct needs q³ ≤ b.
- Together these need b ≲ 16. Above that, at most one of the two powers can
  be structured, which is p1-structure's sweet spot, already measured to
  leave the cube random.

### 2c. Rotation inversion on a search batch

Fix a prefix and let the low h digits of n run over a block R < b^h. In the
middle third of n³, every digit above about position L + 2h + 1 is a linear
rotation {A + B·R} in R. The quadratic term 3cR² reaches only the bottom
2h+1 digits of the middle third. This is the
[middle-digits](../middle-digits/REPORT.md) structure lemma with its
quadratic coefficient made negligible.

The hits of a rotation on a target cylinder can be listed by continued
fractions in O(log) time plus output. So j ≤ h such middle digits can be
filtered at a cost proportional to the survivors.

**Why it does not help.** The hits are not digit-local in R, so the
bottom-edge filter (two output digits per input digit, by depth-first search
on R's digits) cannot prune the same enumeration. A free block of h digits
buys either 2h bottom-edge digits or at most h middle digits, not both. That
is a rate of 1 per certified digit, the same as the lattice certificates in
[p1-algorithm](../p1-algorithm/REPORT.md), and worse than the edges' ½.

### 2d. Where the remaining algorithmic gap sits

The overlap join's cost grows like e^{0.81b}, and the ceiling for any
prefix-and-suffix certificate is e^{0.52b}. The difference is exactly the
factor for digits being distinct *across* the two lists.

- At practical bases the optimal join has about one entry per key on each
  side, so there is nothing to exploit.
- With larger buckets, listing all cross-compatible pairs is an
  orthogonal-vectors problem: digit sets of about 0.4b each in a universe of
  b. No output-sensitive method for it is known.
- Colour coding, which the earlier work modelled, reaches the ceiling only as
  b → ∞.

A method that lists disjoint pairs in time close to their number would bring
base ~100 near reach for the public network (ceiling about 10²¹ checks per
expected solution there). That is the most concrete open algorithmic target.
Even the ceiling leaves base 118 at about 10²⁴.

## 3. What would change the picture

The list in [PROGRESS.md](../../PROGRESS.md) is unchanged:

- a certificate for the cube's middle third, or for cross-list disjointness,
  that costs less than one input digit per output digit;
- a theorem on digit statistics of cubes at exponential precision;
- a real shortfall of rare analogue events. None has appeared, including in
  D1's 1,930 exact (1,2)-nice hits.

## Files

- `odds.py`: remaining odds from the saved snapshots and the existing model.
  Output is in `results/odds.txt`.
- `window_digits_check.py`: the numerical check of the shared digit set in
  section 2b.
- `results/public-bases-2026-11-29.json`: per-base range and checked counts.
- `results/public-search-rate-2026-11-29.json`: daily searched range by user
  and mode.
- `results/public-top-niceness-2026-11-29.json`: every public notable number
  with niceness ≥ 0.96.

## Sources

- Public API, queried 2026-11-29:
  [bases](https://data.nicenumbers.net/bases?select=id,range_start,range_end,range_size,checked_detailed,checked_niceonly&order=id.asc),
  [daily rate](https://data.nicenumbers.net/cache_search_rate_daily?order=date.desc&limit=40),
  [notable numbers](https://data.nicenumbers.net/cache_notable_numbers?select=number,niceness,base,num_uniques&niceness=gte.0.96&order=niceness.desc)
- Client changelog: [wasabipesto/nice CHANGELOG.md](https://github.com/wasabipesto/nice/blob/main/CHANGELOG.md)
  (v3.3.0 entry on the unsound cross-check)
- Model: `critique/scripts/reachability.py`, `critique/results/reachability.json`
