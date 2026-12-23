import NicenessConjectures.Lemmas

/-!
# Exact counts at levels zero and one

The analytic comparison enters only as a hypothesis of the last two theorems.
All counts use the root sets in the original problem.
-/

namespace Niceness.Audit

/-- The first pair doubles its even digit and the second doubles its odd digit. -/
def swaps (b : ℕ) : Finset (ℕ × ℕ) := (Finset.range (b / 2)).offDiag

theorem mem_swaps {b : ℕ} {p : ℕ × ℕ} :
    p ∈ swaps b ↔ p.1 < b / 2 ∧ p.2 < b / 2 ∧ p.1 ≠ p.2 := by
  simp only [swaps, Finset.mem_offDiag, Finset.mem_range]

theorem card_swaps (b : ℕ) : (swaps b).card = b / 2 * (b / 2 - 1) := by
  rw [swaps, Finset.offDiag_card, Finset.card_range, Nat.mul_sub, Nat.mul_one]

/-- The exact multiplicities of all paired labels. For even bases the pairs
cover the alphabet. -/
def HasProfile (b i j : ℕ) (w : List ℕ) : Prop :=
  ∀ k < b / 2,
    w.count (2 * k) = (if k = i then 2 else if k = j then 0 else 1) ∧
    w.count (2 * k + 1) = (if k = j then 2 else if k = i then 0 else 1)

instance (b i j : ℕ) (w : List ℕ) : Decidable (HasProfile b i j w) :=
  inferInstanceAs (Decidable (∀ k < b / 2, _))

/-- The roots of the sieve with one prescribed profile. -/
def profileRoots (b : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (A b).filter (fun n => HasProfile b p.1 p.2 (word b 2 3 n))

def profileCount (b i j : ℕ) : ℕ := (profileRoots b (i,j)).card

private def evens (b : ℕ) (w : List ℕ) :=
  (Finset.range (b / 2)).filter (fun k => w.count (2 * k) = 2)

private def odds (b : ℕ) (w : List ℕ) :=
  (Finset.range (b / 2)).filter (fun k => w.count (2 * k + 1) = 2)

private theorem mem_evens {b k : ℕ} {w : List ℕ} :
    k ∈ evens b w ↔ k < b / 2 ∧ w.count (2 * k) = 2 := by
  simp only [evens, Finset.mem_filter, Finset.mem_range]

private theorem mem_odds {b k : ℕ} {w : List ℕ} :
    k ∈ odds b w ↔ k < b / 2 ∧ w.count (2 * k + 1) = 2 := by
  simp only [odds, Finset.mem_filter, Finset.mem_range]

private theorem profile_iff_singletons {b : ℕ} {p : ℕ × ℕ} {w : List ℕ}
    (hp : p ∈ swaps b) :
    HasProfile b p.1 p.2 w ↔
      PairBalanced b w ∧ evens b w = {p.1} ∧ odds b w = {p.2} := by
  obtain ⟨hi, hj, hne⟩ := mem_swaps.mp hp
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [(h k hk).1, (h k hk).2]
      split_ifs <;> omega
    · ext k
      rw [mem_evens, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hc⟩
        rw [(h k hk).1] at hc
        split_ifs at hc <;> omega
      · rintro rfl
        exact ⟨hi, by simp [(h _ hi).1]⟩
    · ext k
      rw [mem_odds, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hc⟩
        rw [(h k hk).2] at hc
        split_ifs at hc <;> omega
      · rintro rfl
        exact ⟨hj, by simp [(h _ hj).2]⟩
  · rintro ⟨hbal, he, ho⟩ k hk
    have h₁ : w.count (2 * k) = 2 ↔ k = p.1 := by
      simpa only [mem_evens, hk, true_and, Finset.mem_singleton] using Finset.ext_iff.mp he k
    have h₂ : w.count (2 * k + 1) = 2 ↔ k = p.2 := by
      simpa only [mem_odds, hk, true_and, Finset.mem_singleton] using Finset.ext_iff.mp ho k
    have := hbal k hk
    split_ifs <;> omega

theorem atLevel_one_iff {b : ℕ} {w : List ℕ} :
    AtLevel b 1 w ↔ ∃ p ∈ swaps b, HasProfile b p.1 p.2 w := by
  change (PairBalanced b w ∧ (evens b w).card = 1 ∧ (odds b w).card = 1) ↔ _
  constructor
  · rintro ⟨hbal, he, ho⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp ho
    have ⟨hi', hei⟩ := mem_evens.mp (show i ∈ evens b w by rw [hi]; simp)
    have ⟨hj', hoj⟩ := mem_odds.mp (show j ∈ odds b w by rw [hj]; simp)
    have hij : i ≠ j := by
      rintro rfl
      have := hbal i hi'
      omega
    have hp : (i,j) ∈ swaps b := mem_swaps.mpr ⟨hi', hj', hij⟩
    exact ⟨(i,j), hp, (profile_iff_singletons hp).mpr ⟨hbal, hi, hj⟩⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨hbal, he, ho⟩ := (profile_iff_singletons hp).mp h
    exact ⟨hbal, Finset.card_eq_one.mpr ⟨_, he⟩, Finset.card_eq_one.mpr ⟨_, ho⟩⟩

theorem profileRoots_disjoint (b : ℕ) :
    (swaps b : Set (ℕ × ℕ)).PairwiseDisjoint (profileRoots b) := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  have h₁ := (profile_iff_singletons hp).mp (Finset.mem_filter.mp hn).2
  have h₂ := (profile_iff_singletons hq).mp (Finset.mem_filter.mp hn').2
  apply hpq
  exact Prod.ext (by simpa using h₁.2.1.symm.trans h₂.2.1)
    (by simpa using h₁.2.2.symm.trans h₂.2.2)

/-- Each level-one root occurs in exactly one summand. -/
theorem q_one_eq_sum (b : ℕ) :
    Q b 2 3 1 = ∑ p ∈ swaps b, profileCount b p.1 p.2 := by
  have h : (A b).filter (fun n => AtLevel b 1 (word b 2 3 n)) =
      (swaps b).biUnion (profileRoots b) := by
    ext n
    simp only [Finset.mem_filter, atLevel_one_iff, Finset.mem_biUnion, profileRoots]
    constructor
    · rintro ⟨hn, p, hp, hw⟩
      exact ⟨p, hp, hn, hw⟩
    · rintro ⟨p, hp, hn, hw⟩
      exact ⟨hn, p, hp, hw⟩
  exact (congrArg Finset.card h).trans (Finset.card_biUnion (profileRoots_disjoint b))

theorem atLevel_zero_iff_nice {b n : ℕ} (hb : 2 ≤ b) (he : Even b) :
    AtLevel b 0 (word b 2 3 n) ↔ Nice b n := by
  rw [← kNice_one_iff hb]
  let w := word b 2 3 n
  change (PairBalanced b w ∧ (evens b w).card = 0 ∧ (odds b w).card = 0) ↔
    ∀ d < b, w.count d = 1
  obtain ⟨m, hm⟩ := he
  rw [Finset.card_eq_zero, Finset.card_eq_zero]
  constructor
  · rintro ⟨hbal, h₁, h₂⟩ d hd
    have hk : d / 2 < b / 2 := by omega
    have hev : w.count (2 * (d / 2)) ≠ 2 := by
      intro h
      have hmem := mem_evens.mpr ⟨hk, h⟩
      rw [h₁] at hmem
      exact Finset.notMem_empty _ hmem
    have hod : w.count (2 * (d / 2) + 1) ≠ 2 := by
      intro h
      have hmem := mem_odds.mpr ⟨hk, h⟩
      rw [h₂] at hmem
      exact Finset.notMem_empty _ hmem
    have := hbal (d / 2) hk
    rcases show d = 2 * (d / 2) ∨ d = 2 * (d / 2) + 1 by omega with h | h <;>
      rw [h] <;> omega
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [h (2 * k) (by omega), h (2 * k + 1) (by omega)]
    · ext k
      simp only [mem_evens, Finset.notMem_empty, iff_false]
      rintro ⟨hk, hc⟩
      have := h (2 * k) (by omega)
      omega
    · ext k
      simp only [mem_odds, Finset.notMem_empty, iff_false]
      rintro ⟨hk, hc⟩
      have := h (2 * k + 1) (by omega)
      omega

theorem q_zero_eq_niceList {b : ℕ} (hb : 2 ≤ b) (he : Even b) :
    Q b 2 3 0 = (niceList b).length := by
  rw [niceList, Finset.length_sort]
  change ((A b).filter (fun n => AtLevel b 0 (word b 2 3 n))).card = _
  apply congrArg Finset.card
  ext n
  rw [Finset.mem_filter, Finset.mem_filter, atLevel_zero_iff_nice hb he]
  exact ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩,
    fun h => ⟨h.2.mem_A hb, h.2⟩⟩

theorem q_one_bound {b : ℕ} (hb : 2 ≤ b) (he : Even b)
    (h : ∀ p ∈ swaps b, profileCount b p.1 p.2 ≤ (niceList b).length) :
    Q b 2 3 1 ≤ b / 2 * (b / 2 - 1) * Q b 2 3 0 := by
  rw [q_one_eq_sum, q_zero_eq_niceList hb he, ← card_swaps]
  calc
    _ ≤ ∑ _p ∈ swaps b, (niceList b).length := Finset.sum_le_sum h
    _ = _ := by simp

/-- A uniform comparison for the individual profiles implies precisely the
first conjecture as stated upstream. -/
theorem conj1_of_profiles
    (h : ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
      ∀ p ∈ swaps b, profileCount b p.1 p.2 ≤ (niceList b).length) : conj1 := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, ?_⟩
  intro b hf hb
  have h := hB b hf hb
  obtain ⟨k, hk, _, rfl⟩ := hf
  have hbase : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  exact q_one_bound hbase (even_two.pow_of_ne_zero (by omega)) h

/-- Uniform relative estimates for the ordinary count and the fourfold
profile counts suffice. A single common cutoff at error 1/2 already works. -/
theorem conj1_of_uniform_relative_error (M : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
      |((niceList b).length : ℝ) - M b| ≤ ε * M b ∧
      ∀ p ∈ swaps b, |4 * (profileCount b p.1 p.2 : ℝ) - M b| ≤ ε * M b) :
    conj1 := by
  obtain ⟨B, hB⟩ := h (1 / 2) (by norm_num)
  apply conj1_of_profiles
  refine ⟨B, ?_⟩
  intro b hf hb p hp
  have ⟨h₀, h₁⟩ := hB b hf hb
  have hlow := (abs_le.mp h₀).1
  have hhigh := (abs_le.mp (h₁ p hp)).2
  have hpos : 0 ≤ M b := by linarith [abs_nonneg (((niceList b).length : ℝ) - M b)]
  have hcmp : (profileCount b p.1 p.2 : ℝ) ≤ ((niceList b).length : ℝ) := by linarith
  exact_mod_cast hcmp

end Niceness.Audit
