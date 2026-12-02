# Parallel attack, started 2026-09-26

Goal: a second nice number (explicit, or proved to exist) or a proof that 69
in base 10 is the only one. Nothing else counts.

**2026-09-27 review:** [Five next hypotheses and research priorities](NEXT_HYPOTHESES.md)
assesses these results alongside `critique/` and the earlier research and
proposes bounded intermediate tests.

**2026-09-28 follow-up:** four of the five were tested, one folder each. None
changes the picture: the two search ideas (H1, H2) and the solver idea (H5)
fail on the k-nice testbed, and the congruence question (H3) is settled the
way the model predicts, with a theorem for the modulus b+1.

| Folder | Hypothesis | Verdict |
|---|---|---|
| `h1-domains/` | H1. Exact domains of the cube's middle digits reject whole batches | **Killed.** With 2–3 free root digits the middle domains are the whole alphabet and add zero rejections; with 1 free digit they add at most 9×10⁻⁶ of the roots (threshold was 10%). 23 configurations, 5.4×10⁹ roots, all 60 known witnesses preserved. [Report](h1-domains/REPORT.md) |
| `h2-sampler/` | H2. Subset simulation with digit proposals beats uniform sampling | **Killed.** At equal budget it finds 0–0.8× as many distinct witnesses as uniform sampling, worse as the base grows; seeds collapse to 1–12% of the ancestors and no episode ever reaches the final level by conditioning. [Report](h2-sampler/REPORT.md) |
| `h3-covering/` | H3. Pandigital splits realize every residue pair the digit sum allows | **Confirmed and partly proved.** Exhaustive for every M ≤ b² coprime to b at bases 10–18 (1,057 cases, no failure); theorem with proof for M = b+1 in every base b ≥ 10; class DP for b²−1 to base 24. No congruence obstruction exists at these moduli. The general statement is Theorem 5 of Haskin's nice-numbers-lean; this adds tables and an explicit threshold. [Report](h3-covering/REPORT.md) |
| `h5-sat-witness/` | H5. SAT finds a first witness faster on satisfiable instances | **Killed.** Time to a first verified witness is 10⁵ times the enumerator's on thrice-nice bases 9–10 (85–285 s against 0.2–2 ms), and from twice-nice base 14 on the solver finds nothing within 400–600 s where the enumerator needs at most 0.08 s. [Report](h5-sat-witness/REPORT.md) |
| `h4-typical-coverage/` | H4. Conditioned low-order moments cannot force a hit | **Proved.** A distribution with no pandigital outcomes matches every symmetric digit-count statistic of degree below 2⌊(b−1)/5⌋ and every set of fewer than ⌊(b−1)/5⌋ positions. Same folder: typical coverage 1 − 1/e proved for actual squares and cubes; a residue family searched in 19 bases (only 69); base-32 near-miss levels 3, 3, 4, 4, 4, 6 with levels 1–2 empty. [Report](h4-typical-coverage/REPORT.md) |
| `directions/` | Seven research directions for the next agents, ranked, each with goal, plan, deliverables and stop rules; includes a first pass of exact (1,2)-nice counts (55 hits against 77 expected, bases 6–21) | [Index](directions/README.md) |
| `middle-digits/` | The structural theory the wall was missing: what the cube's middle digits are as functions of the root | **Described and partly proved.** Along any batch they are digit-codings of degree-≤3 polynomial sequences with coefficients that are digit-tails of 3c², 3c, c³ (exact lemma); the coefficients are equidistributed over batches in the Weyl regime (theorem); the polynomial model matches measured domain statistics to 0.2–1% where iid fails; degenerate batches occur at 10⁻⁶–10⁻³; large-batch uniformity and full sensitivity proved and measured. No algorithm follows. [Report](middle-digits/REPORT.md) |
| `nov29-review/` | November 29 status check and fresh attempt: complement roots, two-denominator rational roots, rotation inversion on the cube's middle third | **No new route.** Each idea reduces to a closed case (fixed prefix or suffix; q² digit values shared by real and b-adic windows; rate 1 per middle digit). A clash-free overlap join is capped at 2–5 orders of magnitude even if perfect, because list sizes then bind. Public search now complete through base 60 in nice-only mode, base 62 at 48%; 0.14% chance in bases 62–65. [Report](nov29-review/REPORT.md) |
| `key-major-join/` | A faster CPU search: the overlap join run key by key over a whole base, with one trailing-digit candidate tested against 512 leading-digit candidates at once through lookup tables, and vectorized certificates and survivor checks | **15–24× per thread, short of the 100× goal.** 1.15×10¹⁴, 5.8×10¹³ and 1.7×10¹³ numbers/s at bases 62, 60 and 58, against 4.8×10¹², 2.6×10¹² and 1.1×10¹² for the public client's CPU join on the same machine. Survivors exact against brute force at bases 28–38. 100× is out of reach: the bit-sliced pair test alone (0.03 cycles per pair) exceeds the 100× budget at base 62, and other digit splits measured slower. CPU-only, needs AVX-512 IFMA, 1–3 GB. The public search is all GPU (one RX 9070 XT does 2.2×10¹⁵/s, as much as 19 threads of this); a port to the GPU client plausibly gains 3–15× (estimate, corrected from 1–2×). [Report](key-major-join/REPORT.md) |
| `gpu-ceiling/` | Whether any search speedup of 100× or more can hold on the GPU client | **No, not in the overlap-join family.** The client's GPU path does 2.3×10⁻⁴ pair tests per number at base 62, as many as the best join shapes. Shared-memory bandwidth caps any overlap join at about 55× the client on an RX 9070 XT (realistic 12–19×). Beyond that would need new mathematics, and each route is closed: the digit-sum class is provably the only congruence that niceness imposes on the digits as a set, the two lists' digit sets are measured to be as unrelated as random draws, and the cube's middle third is the known wall. [Report](gpu-ceiling/REPORT.md) |
| `key-major-gpu/` | The key-major join as GPU kernels in CubeCL 0.10, the client's framework (Metal, Vulkan, CUDA, HIP), for a side-by-side measurement against the client's GPU path | **Built and exact; not yet measured on a GPU.** On a software Vulkan driver it matches brute force exactly at bases 28–45 and a CPU join on base-62 keys. [HANDOFF.md](key-major-gpu/HANDOFF.md) has the Mac measurement; the client's production rate on an Apple M4 at base 62 is 8.4×10¹³ numbers/s. [README](key-major-gpu/README.md) |

Five hypotheses run in parallel, one folder each. Each folder gets a
`REPORT.md` with the verdict, the numbers behind it, and code.

| Folder | Path | Hypothesis | Killed if |
|---|---|---|---|
| `p1-structure/` | 1 | A structured family of (n, b) boosts the chance of niceness by about e^(cb), like the families behind the Hadamard-668 and rank-31 records | Family size × boost stays ≪ 1 at every base ≤ 1000 |
| `p1-algorithm/` | 1 | An algorithm certifies middle digits for many candidates at once, beating edge enumeration | No gain over the edge rate on the k-nice testbed |
| `p3-analogues/` | 3 | Exact twice- and thrice-nice counts at rarer bases fall below the random model | Counts match the model |
| `p3-obstruction/` | 3 | The deficiency-2 shortfall has an arithmetic cause that could scale to a nonexistence proof | Shortfall explained or gone |
| `p2-existence/` | 2 | Some very large base provably contains a nice number | No approach closes its exponent bookkeeping |
