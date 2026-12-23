import NicenessConjectures.Lemmas

/-!
# The finite strip induction in Section 9

All exponents are in units of log base N. At depth a the interval [a,j-a]
has been covered for each power j. The analytic estimate for extending a
region is a separate hypothesis. The geometry and rounding are unconditional.
-/

namespace Niceness.Audit

noncomputable def stripP (a : ℝ) : ℝ := (a / 2 + min a (1/2)) / 2
noncomputable def stripNext (a : ℝ) : ℝ := (a + stripP a) / 2

noncomputable def stripDepth (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => stripNext (stripDepth a n)

/-- A concrete scale small enough for all the strict gaps. -/
noncomputable def stripRadius (a : ℝ) := min a (1-a) / 10000

theorem strip_contraction {a : ℝ} (ha : 0 < a) :
    0 < stripNext a ∧ stripNext a ≤ 7/8 * a := by
  have hm : 0 < min a (1/2) := lt_min ha (by norm_num)
  unfold stripNext stripP
  constructor <;> linarith [min_le_left a (1/2)]

theorem strip_depth_bounds {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    0 < stripDepth a n ∧ stripDepth a n < (7/8 : ℝ)^n := by
  induction n with
  | zero => simpa [stripDepth] using And.intro ha ha'
  | succ n ih =>
    have hs := strip_contraction ih.1
    rw [stripDepth, pow_succ]
    exact ⟨hs.1, lt_of_le_of_lt hs.2 (by linarith [ih.2])⟩

theorem strip_depth_unit {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    0 < stripDepth a n ∧ stripDepth a n < 1 := by
  have h := strip_depth_bounds ha ha' n
  exact ⟨h.1, lt_of_lt_of_le h.2 (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem strip_reaches {a ε : ℝ} (ha : 0 < a) (ha' : a < 1) (hε : 0 < ε) :
    ∃ n : ℕ, stripDepth a n < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (7/8 : ℝ) < 1)
  exact ⟨n, (strip_depth_bounds ha ha' n).2.trans hn⟩

private structure StripGaps (a p r : ℝ) : Prop where
  pos : 0 < r
  left : 2000*r < p
  right : p + 2000*r < 1
  bottom : p + 500*r < stripNext a
  inner : a + 500*r < 2*p
  middle : 2*p + 500*r < 1

private theorem strip_gaps {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    StripGaps a (stripP a) (stripRadius a) := by
  by_cases h : a ≤ 1/2
  · have h' : a ≤ 1-a := by linarith
    constructor <;> simp only [stripNext, stripP, stripRadius, min_eq_left h, min_eq_left h'] <;>
      linarith
  · have h' : 1-a ≤ a := by linarith
    constructor <;> simp only [stripNext, stripP, stripRadius, min_eq_right (le_of_not_ge h),
      min_eq_right h'] <;> linarith

theorem strip_low_rule {a x : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : stripNext a ≤ x) (hx' : x ≤ a) :
    x/2 < stripP a ∧ stripP a < min x (1/2) := by
  obtain ⟨hr, _, _, hb, hi, hm⟩ := strip_gaps ha ha'
  exact ⟨by linarith, lt_min (by linarith) (by linarith)⟩

theorem strip_high_rule {a x : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hx : 1-a ≤ x) (hx' : x ≤ 1-stripNext a) :
    max x (1/2) < 1-stripP a ∧ 1-stripP a < (1+x)/2 := by
  obtain ⟨hr, _, _, hb, hi, hm⟩ := strip_gaps ha ha'
  exact ⟨max_lt (by linarith) (by linarith), by linarith⟩

/-- p and q denote the exponents of the two choices of P, and s that of R.
The target bounds allow a displacement of up to s at either end. The last
two bounds put every point of the nonlinear interval back in the old region. -/
structure StripRanges (a p q s : ℝ) : Prop where
  pos : 0 < s
  lowScale : 1000*s < p ∧ p + 1004*s < 1
  highScale : 1000*s < q ∧ q + 1004*s < 1
  lowTarget : ∀ t : ℝ, stripNext a - s ≤ t → t ≤ a + s →
    p + 100*s < t ∧ t < 2*p - 100*s
  highTarget : ∀ j t : ℝ, j - a - s ≤ t → t ≤ j - stripNext a + s →
    j - 2 + 2*q + 100*s < t ∧ t < j - 1 + q - 100*s
  lowPrior : ∀ j u : ℝ, 2*p ≤ u → u ≤ j - 2 + 2*p + 4*s →
    a < u ∧ u < j - 1
  highPrior : ∀ j u : ℝ, 2*q ≤ u → u ≤ j - 2 + 2*q + 4*s →
    1 < u ∧ u < j - a

theorem strip_ranges_of_perturbation {a p q s : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hs : 0 < s) (hs' : s ≤ stripRadius a)
    (hp : stripP a - s ≤ p) (hp' : p ≤ stripP a + s)
    (hq : 1 - stripP a - s ≤ q) (hq' : q ≤ 1 - stripP a + s) :
    StripRanges a p q s := by
  obtain ⟨hr, hl, hu, hb, hi, hm⟩ := strip_gaps ha ha'
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · intro t ht ht'
    constructor <;> linarith
  · intro j t ht ht'
    constructor <;> linarith
  · intro j u h h'
    constructor <;> linarith
  · intro j u h h'
    constructor <;> linarith

/-- Exponent of the base power b^{floor(xL)}, expressed as a power of N. -/
noncomputable def stripRound (L : ℕ) (x : ℝ) : ℝ := (⌊x * L⌋₊ : ℝ) / L

private theorem strip_round_bounds {L : ℕ} {x : ℝ} (hL : 0 < (L : ℝ)) (hx : 0 ≤ x) :
    x - 1 / L < stripRound L x ∧ stripRound L x ≤ x := by
  unfold stripRound
  constructor
  · rw [lt_div_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']
    exact Nat.sub_one_lt_floor _
  · rw [div_le_iff₀ hL]
    exact Nat.floor_le (mul_nonneg hx hL.le)

/-- The two P choices are rounded independently. Their exponents need
not sum to one. One digit of movement is harmless for either choice. -/
def RoundedStrip (a : ℝ) (L : ℕ) : Prop :=
  1 / (L : ℝ) ≤ stripRound L (stripRadius a) ∧
  StripRanges a (stripRound L (stripP a)) (stripRound L (1-stripP a))
    (stripRound L (stripRadius a))

theorem strip_rounded_eventually {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, RoundedStrip a L := by
  obtain ⟨hr, hl, hu, _, _, _⟩ := strip_gaps ha ha'
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 / stripRadius a)
  refine ⟨L₀, ?_⟩
  intro L hL
  have hlarge : 2 / stripRadius a < (L : ℝ) := lt_of_lt_of_le hL₀ (by exact_mod_cast hL)
  have hpos : 0 < (L : ℝ) := lt_trans (by positivity) hlarge
  have ht : 1 / (L : ℝ) + 1 / L < stripRadius a := by
    rw [← add_div, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at hlarge
    linarith
  have hstep : (0 : ℝ) < 1 / L := by positivity
  have ⟨hs, hs'⟩ := strip_round_bounds hpos hr.le
  have ⟨hp, hp'⟩ := strip_round_bounds hpos (show 0 ≤ stripP a by linarith)
  have ⟨hq, hq'⟩ := strip_round_bounds hpos (show 0 ≤ 1-stripP a by linarith)
  exact ⟨by linarith, strip_ranges_of_perturbation ha ha' (by linarith) hs'
    (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem strip_common_cutoff {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ i < n, RoundedStrip (stripDepth a i) L := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    have h := strip_depth_unit ha ha' n
    obtain ⟨C, hC⟩ := strip_rounded_eventually h.1 h.2
    refine ⟨max B C, ?_⟩
    intro L hL i hi
    obtain ⟨hb, hc⟩ := max_le_iff.mp hL
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hB L hb i hlt
    · exact hC L hc

/-- An arbitrary predicate on a power and a normalized position. -/
def StripCovered (P : ℝ → ℝ → Prop) (a : ℝ) : Prop :=
  ∀ j : ℝ, j = 2 ∨ j = 3 → ∀ t : ℝ, a ≤ t → t ≤ j-a → P j t

/-- The square and cube nonlinear windows needed for one progression. -/
def StripPrior (P : ℝ → ℝ → Prop) (p s : ℝ) : Prop :=
  ∀ j : ℝ, j = 2 ∨ j = 3 → ∀ u : ℝ, 2*p ≤ u → u ≤ j-2+2*p+4*s → P j u

/-- The local extension principle used by the geometric induction. -/
def StripTransfer (P : ℝ → ℝ → Prop) : Prop :=
  ∀ p s : ℝ, 0 < s → 1000*s < p → p+1004*s < 1 → StripPrior P p s →
    ∀ j : ℝ, j = 2 ∨ j = 3 → ∀ t : ℝ,
      (p + 100*s < t ∧ t < 2*p - 100*s) ∨
      (j - 2 + 2*p + 100*s < t ∧ t < j - 1 + p - 100*s) → P j t

/-- Both extensions use only the previous region. Neither depends on
any estimate proved in the other half of the same step. -/
theorem strip_covered_step {P : ℝ → ℝ → Prop} {a p q s : ℝ}
    (ha : a < 1) (h : StripCovered P a) (ht : StripTransfer P)
    (g : StripRanges a p q s) : StripCovered P (stripNext a) := by
  have hl : StripPrior P p s := by
    intro j hj u hu hu'
    obtain ⟨h₀, h₁⟩ := g.lowPrior j u hu hu'
    exact h j hj u h₀.le (by linarith)
  have hh : StripPrior P q s := by
    intro j hj u hu hu'
    obtain ⟨h₀, h₁⟩ := g.highPrior j u hu hu'
    exact h j hj u (by linarith) h₁.le
  have hs := g.pos
  intro j hj t h₁ h₂
  by_cases hlow : t < a
  · exact ht p s hs g.lowScale.1 g.lowScale.2 hl j hj t
      (.inl (g.lowTarget t (by linarith) (by linarith)))
  by_cases hhigh : j-a < t
  · exact ht q s hs g.highScale.1 g.highScale.2 hh j hj t
      (.inr (g.highTarget j t (by linarith) (by linarith)))
  exact h j hj t (le_of_not_gt hlow) (le_of_not_gt hhigh)

theorem strip_induction {P : ℝ → ℝ → Prop} {a : ℝ} {L n : ℕ}
    (ha : 0 < a) (ha' : a < 1) (base : StripCovered P a) (ht : StripTransfer P)
    (h : ∀ i < n, RoundedStrip (stripDepth a i) L) : StripCovered P (stripDepth a n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have hold := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    exact strip_covered_step (strip_depth_unit ha ha' n).2 hold ht (h n n.lt_succ_self).2

/-- Full digit grid outside the covered interval. The grid includes the
leading positions even when a canonical word is shorter than jL digits. -/
noncomputable def stripOutside (L j : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range (j*L)).filter fun i =>
    ((i : ℝ)+1) / L < a ∨ (j : ℝ) - a < ((i : ℝ)+1) / L

theorem strip_outside_card {L : ℕ} (hL : 0 < L) (j : ℕ) (a : ℝ) :
    (stripOutside L j a).card ≤ 2 * ⌈a * L⌉₊ := by
  let m := ⌈a * L⌉₊
  let rev : ℕ → ℕ := fun i => j*L-1-i
  have hpos : 0 < (L : ℝ) := by exact_mod_cast hL
  have hceil : a * (L : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hsub : stripOutside L j a ⊆
      Finset.range m ∪ (Finset.range m).image rev := by
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
    replace hi := Finset.mem_range.mp hi
    apply Finset.mem_union.mpr
    rcases h with lo | up
    · have hlow := (div_lt_iff₀ hpos).mp lo
      have hm : (i : ℝ) < (m : ℝ) := by linarith
      exact .inl (Finset.mem_range.mpr (by exact_mod_cast hm))
    · have hhigh := (lt_div_iff₀ hpos).mp up
      have hrev : (rev i : ℝ) = (j : ℝ) * L - 1 - i := by
        unfold rev
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
      have hm : (rev i : ℝ) < (m : ℝ) := by linarith
      have hback : rev (rev i) = i := by unfold rev; omega
      exact .inr (Finset.mem_image.mpr ⟨rev i, Finset.mem_range.mpr (by exact_mod_cast hm), hback⟩)
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (Finset.range m).card + (Finset.range m).card :=
      Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by rw [Finset.card_range, two_mul]

/-- The four leftover ends have fewer than δ b/2 positions in total. -/
theorem strip_outside_small {b : ℕ} {a δ : ℝ} (hb : 5 ≤ b) (ha : 0 < a)
    (hδ : a < δ/16) (hbig : 16 < δ * b) :
    ((stripOutside (rootLen b) 2 a).card : ℝ) + (stripOutside (rootLen b) 3 a).card <
      δ * b / 2 := by
  have hL : 0 < rootLen b := by unfold rootLen; omega
  have hLb : (rootLen b : ℝ) ≤ b := by
    exact_mod_cast (show rootLen b ≤ b by unfold rootLen; omega)
  have hc (j : ℕ) :
      ((stripOutside (rootLen b) j a).card : ℝ) ≤ 2 * (⌈a * rootLen b⌉₊ : ℝ) := by
    exact_mod_cast strip_outside_card hL j a
  have hr := Nat.ceil_lt_add_one (show 0 ≤ a * (rootLen b : ℝ) by positivity)
  have hmul := mul_le_mul_of_nonneg_left hLb ha.le
  have hh := mul_le_mul_of_nonneg_right hδ.le (show (0 : ℝ) ≤ b by positivity)
  linarith [hc 2, hc 3]

/-- A fixed finite number of steps and a common base threshold work for
both powers. The first two conclusions concern only the geometry, and
the third explains precisely where a local extension hypothesis enters. -/
theorem strip_finite_cover {a δ : ℝ} (ha : 0 < a) (ha' : a < 1) (hδ : 0 < δ) :
    ∃ n B : ℕ, ∀ b ≥ B,
      (∀ i < n, RoundedStrip (stripDepth a i) (rootLen b)) ∧
      (((stripOutside (rootLen b) 2 (stripDepth a n)).card : ℝ) +
       (stripOutside (rootLen b) 3 (stripDepth a n)).card < δ * b / 2) ∧
      (∀ P : ℝ → ℝ → Prop, StripCovered P a → StripTransfer P →
        StripCovered P (stripDepth a n)) := by
  obtain ⟨n, hn⟩ := strip_reaches ha ha' (show 0 < δ/16 by positivity)
  obtain ⟨L₀, hL₀⟩ := strip_common_cutoff ha ha' n
  obtain ⟨C, hC⟩ := exists_nat_gt (16 / δ)
  refine ⟨n, 5*L₀+C+5, ?_⟩
  intro b hb
  have hL : L₀ ≤ rootLen b := by unfold rootLen; omega
  have hg := hL₀ (rootLen b) hL
  have hCb : (C : ℝ) ≤ b := by exact_mod_cast (show C ≤ b by omega)
  have hbig : 16 < δ * b := by
    have h := (div_lt_iff₀ hδ).mp (hC.trans_le hCb)
    linarith
  exact ⟨hg, strip_outside_small (by omega) (strip_depth_unit ha ha' n).1 hn hbig,
    fun _ h ht => strip_induction ha ha' h ht hg⟩

end Niceness.Audit
