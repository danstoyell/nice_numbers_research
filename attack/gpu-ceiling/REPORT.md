# No 100× for the GPU client from the overlap join, and why it would take new mathematics

## Verdict

- **I found no search speedup of 100× or more that holds on the GPU client.** The evidence below says none
  exists in the overlap-join family, the design both the public client and my key-major search use.
- **On an RX 9070 XT, no overlap-join shape can beat the client by more than about 55×** (§4).
  - This holds even if tops, bottoms and survivors cost almost nothing on the GPU.
  - With realistic per-item costs, the best shape reaches about 12–19×.
  - The limit is the test of (top, bottom) pairs. No shape gets much below 10⁻⁴ pair tests per number without its
    lists costing more than the tests it saves (§2).
  - Each test reads at least one byte of shared memory. By my estimate the 9070 XT's shared memory serves at most
    about 2.4×10¹³ bytes per second (§4).
- **A 100× method would need one of three new pieces of mathematics** (§3). For each one, either it cannot
  exist or I measured that the structure it would need is absent:
  1. **A second cheap constraint that both sides can check before pairing.** The only one is the digit-sum class
     the join already uses. That is a short proof (§3.1).
  2. **Structure linking a top's digits to a bottom's**, so that disjoint pairs could be found without testing
     them all. A model that treats them as independent predicts the survivor rate inside real keys to within
     2% (§3.3). So there is no such structure to exploit.
  3. **A certificate for the cube's middle third.** Earlier work in this repository closes that route
     ([middle-digits](../middle-digits/REPORT.md)).
- **This corrects the GPU estimate in the key-major report** (§5).
  - I estimated a 1–2× gain from porting it to the GPU. That was too low.
  - Measured on a production field, the client's GPU path does as many pair tests per number as my key-major
    search, but 18× more survivors, 1,600× more full checks, 7× more bottom entries and 29× more top candidates.
  - Removing those plausibly gives 3–15× on the GPU. That is an estimate; I have no GPU to measure it.

## 1. What the GPU client does per number at base 62

The GPU path in [`cubecl_join.rs`](https://github.com/wasabipesto/nice/blob/4c4432f/common/src/cubecl_join.rs)
runs the overlap join with the shape fixed in
[`JoinParams::for_length`](https://github.com/wasabipesto/nice/blob/4c4432f/common/src/overlap_join.rs).
At base 62 that is (t, k, p) = (10, 6, 2): 10 top digits, 6 bottom digits, 2 partition digits.

[`clientcount.rs`](clientcount.rs) counts its work using the client's own `Base` and `FieldSetup` code.
- It ran on field 207116211, which the RX 9070 XT finished on December 2: 10¹⁷ numbers in 14 slices.
- It sampled 3 slices and 6 partitions of each. The output is [`clientcount_62.txt`](clientcount_62.txt).
- Its survivor count, 9.8×10¹¹ for the field, agrees within 7% with the client's own telemetry for that field
  (1.05×10¹²). The full-check count, 6.44×10¹⁰, comes from that telemetry.

| Per number | Client GPU path (10, 6, 2) | Key-major (9, 9, 4) | Client ÷ key-major |
|---|---|---|---|
| Top candidates certified | 1.2×10⁻⁶ | 4.1×10⁻⁸ | 29× |
| Bottom entries built | 6.2×10⁻⁷ | 8.7×10⁻⁸ | 7× |
| Pair tests (key- and class-equal) | 2.3×10⁻⁴ | 2.55×10⁻⁴ | 0.9× |
| Pairs passing the AND | 9.8×10⁻⁶ | 5.3×10⁻⁷ | 18× |
| Full checks | 6.4×10⁻⁷ (telemetry) | 4×10⁻¹⁰ | 1,600× |

The key-major column is from the [key-major report](../key-major-join/REPORT.md).

The client's GPU pair test is already efficient.
- Its transposed AND does about 12 shared-memory OR-loads per bottom per 32 tops, which is 1.5 bytes per pair.
- Four-Russians tables would need 11 loads, because key-major bottoms have 18 digits.
- So the two designs differ in everything except the pair tests, and those cost about the same per pair.

At production speed the 9070 XT does 2.2×10¹⁵ numbers per second ([fleet data](../key-major-join/fleet_share.log)).
That is 5×10¹¹ pair tests per second, about 3–6% of what its shared memory could serve at 1.5 bytes per pair. So
most of the client's GPU time goes to something other than the pair tests.

## 2. The frontier: pair tests against list sizes

[`frontier.py`](frontier.py) samples base 62 with exact arithmetic for every shape (t, k) with t + k > 13. It
measures:
- the pass rates of the top and bottom certificates;
- the rate at which a passing top and a passing bottom have disjoint digit sets.

The output, all 47 shapes, is [`frontier_62.txt`](frontier_62.txt). Per number, with bottoms built once per base as
the key-major search builds them:

| Shape (t, k) | Top candidates | Bottoms | Pair tests | Survivors |
|---|---|---|---|---|
| (9, 9) | 1.5×10⁻⁸ | 8.8×10⁻⁸ | 2.75×10⁻⁴ | 5.8×10⁻⁷ |
| (10, 9) | 5.3×10⁻⁷ | 8.7×10⁻⁸ | 1.39×10⁻⁴ | 1.1×10⁻⁷ |
| (9, 10) | 1.5×10⁻⁸ | 2.8×10⁻⁶ | 1.37×10⁻⁴ | 1.2×10⁻⁷ |
| (10, 10) | 5.4×10⁻⁷ | 2.7×10⁻⁶ | 7.2×10⁻⁵ | 1.9×10⁻⁸ |
| (11, 10) | 1.7×10⁻⁵ | 2.7×10⁻⁶ | 3.5×10⁻⁵ | 3.1×10⁻⁹ |
| (11, 11) | 1.8×10⁻⁵ | 7.4×10⁻⁵ | 1.6×10⁻⁵ | 3.4×10⁻¹⁰ |
| (12, 12) | 5.5×10⁻⁴ | 1.9×10⁻³ | 3.0×10⁻⁶ | 5.4×10⁻¹² |

- **What each extra digit costs.** One more certified digit on either side roughly halves the pair tests. It also
  multiplies that side's list per number by about 35.
- **Only (12, 12) gets 100× fewer pair tests than (9, 9).** It needs 2.4×10⁻³ list items per number. That is
  23,000 times (9, 9)'s, and far more work per number than the client's whole pipeline.
- **The sampling matches real joins.** The same sampling predicts the survivor rates measured inside actual keys:

  | Shape | Sampled | Measured inside keys |
  |---|---|---|
  | (9, 8) | 4.75×10⁻³ | 4.7×10⁻³ |
  | (9, 9) | 2.10×10⁻³ | 2.07×10⁻³ |
  | (9, 10) | 9.05×10⁻⁴ | 8.8×10⁻⁴ |

## 3. Why no new constraint cuts the pair tests

A join can skip pairs only by using something both sides know before they are paired. Below are the candidates.

### 3.1 The digit-sum class is the only residue constraint niceness gives

- **The only information.** Niceness says just that the 62 output digits are a permutation of 0…61.
- **The lemma.** Let Z = n²·b³⁷ + n³ be the 62-digit concatenation. **Z mod M depends only on Z's digit multiset,
  for every arrangement of its digits, if and only if M divides b − 1.**
- **Proof.**
  - If b ≡ 1 (mod M), then Z is congruent to its digit sum.
  - Conversely, swap digits d + 1 and d between positions 1 and 0. That changes Z by b − 1, so M must divide
    b − 1. ∎
- **The same holds partway through the search.** Swapping two middle digits x and y at adjacent positions p + 1 and
  p changes Z by (x − y)(b − 1)·b^p. So the completions of a given (top, bottom) pair fall in more than one residue
  class mod M, unless M divides every such change. For M coprime to b, that requires M to divide (x − y)(b − 1) for
  every pair of middle digits.
- **So the class is the only such constraint.** The only residue condition that follows from the multiset is
  n² + n³ ≡ b(b − 1)/2 (mod b − 1), the class the join already uses as its free key.
- **Two kinds of constraint are left out of the lemma.**
  - *Arithmetic obstructions* (residues no actual square-and-cube pair reaches). [H3](../h3-covering/REPORT.md)
    found none for moduli up to b².
  - *Symmetric statistics* other than the digit sum (sum of squares, number of odd digits). They cannot be computed
    from n without its digits, so they can only be checked at the end. [H4](../h4-typical-coverage/REPORT.md) shows
    they cannot force or forbid a hit.
- **Everything else is pairwise distinctness** of output digits:
  - within a top or within a bottom, which the certificates check;
  - between a top and a bottom, which the pair test checks;
  - on positions that depend on both, the cross digits.

### 3.2 Cross digits only re-cut the same frontier

- **What the cross digits are.** Write n = Q·b^k + R. The digits of n² and n³ just above the bottom block are
  (⌊R²/b^k⌋ + 2R·Q) and (⌊R³/b^k⌋ + 3R²·Q) mod b^j.
- **They are affine in the top's lowest digits.** For a fixed bottom, they depend on the top only through
  u = Q mod b^j, and linearly.
- **Using them before pairing changes nothing.** To use them, tops must be grouped by u. Each group then sees the
  bottom extended by j digits. That is exactly shape (t, k + j), with its list cost, so it lands on the same frontier
  (§2).

The same holds for the variants I worked through. These figures are my operation-count estimates, not
measurements:
- **Grouping tops by u into GPU words, plus a table of valid u per bottom.** Per number this costs about
  1.2–1.6×10⁻⁴ GPU operations whether j is 0, 1, 2 or 3.
- **Enumerating, per bottom, the u whose cross digits are valid.** This costs more than testing the key's tops
  directly, because the key's tops are a sparse 13% of the u space.
- **A dual tree** that prunes pairs of top and bottom prefixes on their shared digits. Below the leaves, prefixes
  share too few digits: about 6 per side at depth 3, which removes only about 45% of pairs, and the digit-sum class
  cannot be applied until the leaves.

### 3.3 The digit sets behave as independent: disjoint pairs cannot be found without testing them

- **The measurement.** §2's sampling draws tops and bottoms independently, and it reproduces the in-key survivor
  rates to within 2%. So within a key and class, a top's digit set and a bottom's are as unrelated as two
  independent draws.
- **Why that is expected.** Both are digit codings of polynomial values, which the
  [middle-digits](../middle-digits/REPORT.md) theorem shows are equidistributed.
- **What it implies.** Finding disjoint pairs among such sets is the orthogonal-vectors problem. The sets have about
  17 and 18 digits out of 62, and about 2×10⁻³ of pairs are disjoint. There is no known method that avoids testing
  most pairs at that density. Two attempts, by calculation rather than measurement:
  - A recursive split on single digits reduces pair work 0.92× per level, while multiplying list work 1.7×.
  - Tops grouped into 32-wide words by Q share only the leading 2–3 output digits. A one-AND check on those then
    skips 50–60% of words, so at most about 2× on the pair tests.

### 3.4 The middle third

The cube's middle third depends on every digit of n. Prefixes, suffixes, progressions and their statistics cannot
certify it ([middle-digits](../middle-digits/REPORT.md), closed in [directions](../directions/README.md)).

The repository's 80% ceiling sits 7 orders of magnitude below the ideal clash-free join at base 64
([nov29 review §2d](../nov29-review/REPORT.md)). That gap is the list-size wall of §2: certifying more edge digits
needs longer prefixes and suffixes, whose lists grow about 35-fold per digit.

## 4. The GPU ceiling

[`ceiling.py`](ceiling.py) prices every shape of §2 on an RX 9070 XT and compares it with the client's measured
2.2×10¹⁵ numbers per second. The output is [`ceiling_62.txt`](ceiling_62.txt).

- **Pair tests are priced by shared-memory bandwidth.** These are my estimates: 64 compute units × 64–128 bytes per
  clock × 2.97 GHz.
  - *Optimistic:* 2.4×10¹³ B/s and 1 byte per pair, using 8-digit four-Russians groups.
  - *Realistic:* 1.2×10¹³ B/s and 1.375 bytes per pair, using 6-digit groups.
- **Tops, bottoms and survivors are priced by 32-bit operations.**
  - *Optimistic:* 2.4×10¹³ operations per second, with 100 per top candidate, 20 per bottom and 50 per survivor.
  - *Realistic:* 1.2×10¹³ per second, with 300, 30 and 100.
- **Left out:**
  - word-fill losses where a key and class have fewer than 32 tops;
  - table builds;
  - cross digits beyond the first;
  - full checks.

  So these are upper bounds.

| Assumptions | Best shape | Speedup over the client |
|---|---|---|
| Optimistic | (10, 9) or (9, 10) | 55× (60× at (10, 10), but about 38× once its 13-top words are counted) |
| Realistic | (9, 10) | 19× |
| Realistic | (9, 9), the key-major CPU shape | 12× |

- **The pair tests set the limit.** Even with every other stage free, the best shape's pair tests alone cost
  5.8×10⁻¹⁸ s per number under the optimistic assumptions: 79× the client. Every shape that does fewer pair tests
  pays more in list items.
- **Matrix units do not help.** INT8 or INT4 matrix multiply needs 64 multiply-adds per pair against a 62-digit
  mask. At the few hundred dense TOPS such GPUs quote for those formats, that is fewer pairs per second than
  shared-memory bit tests.

## 5. What is still available, and a correction

- **Porting key-major to the GPU client: plausibly 3–15×.**
  - *Why it would help.* The client's pair tests run at 3–6% of shared-memory peak (§1), so its time goes mostly to
    survivors, full checks and lists. Key-major cuts those 7–1,600× (§1) and keeps the pair tests.
  - *How I got the range.* Suppose the client's AND takes 3–25% of its GPU time (f_AND), and the rest shrinks about
    15× (the counts in §1 shrink 7–1,600×). The new time is then about 1.1·f_AND + (1 − f_AND)/15, which gives
    3–10×. Section 4's realistic costs give 12–19×.
  - *Measuring it* needs a GPU and the client's per-stage timing.
  - *It needs a server change.* Key-major work units are digit slices of a whole base: every n with given digits at
    positions 4–8. They are not contiguous fields.
- **Word clustering of tops:** at most about 2× on the pair tests (§3.3). It helps the client and key-major alike.
- **Correction to the key-major report.**
  - [§7 there](../key-major-join/REPORT.md#7-the-gpu-question) estimated 1–2× on the GPU. It reasoned that the GPU
    kernel already had the bit-sliced AND and fused filtering.
  - That reasoning missed that the client's shape, (10, 6), forces 18× more survivors and 1,600× more full checks
    than (9, 9, 4).
  - The shape is fixed by contiguous fields. Bottoms are rebuilt for every field, so they must stay short.

## 6. What would change this

- **A constraint on n other than its class that niceness forces.** By §3.1 it cannot come from the digit multiset. It
  would have to come from which digit strings are actually squares and cubes. None is known, and the random model
  predicts none.
- **Correlation between the leading digits of P² and P³ and the trailing digits of R² and R³ for P and R that share
  their key digits.** That would contradict the equidistribution behind §3.3 and would show up as a gap between the
  sampled and in-key survivor rates. The measured gap is under 2%.
- **A way to certify the cube's middle digits from partial information.** The repository's theory rules out the
  usual tools for this.

## 7. Reproducing

```
python3 frontier.py 1 > frontier_62.txt       # about 20 minutes on one core
python3 ceiling.py
# client counts: copy clientcount.rs into the client's common/examples at 4c4432f, then
cargo build --release --example clientcount -p nice_common
./target/release/examples/clientcount 62 8436366762397899821056 100000000000000000 14 3 6 1
```

[`clientcount.rs`](clientcount.rs) is my harness. It contains no client code: it only calls the client's public
API.
