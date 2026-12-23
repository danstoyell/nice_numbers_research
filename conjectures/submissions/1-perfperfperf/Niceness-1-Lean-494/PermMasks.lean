import PermMass
import IntegralProducts

/-!
# Absolute Fourier mass for products of digit masks

The masks are arbitrary complex functions of individual digits. Two disjoint
segments per core suffice for a uniform bound of four. Every additional place
at which the mask has small real-frequency correlations contributes its own
multiplicative saving.
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Joint Joint.Perm

variable {p : Params} {b n ℓ : ℕ} {ε : ℝ}

def digitMean (f : Fin b → ℂ) (x : ℝ) : ℂ :=
  (∑ d, f d * wave (-(x*d.val))) / b

def Weak (f : Fin b → ℂ) (ε : ℝ) : Prop :=
  ∀ x : ℝ, ‖∑ d : Fin b, f d * wave (-(x*d.val))‖ ≤ ε*b

theorem mean_weak (hb : 0 < b) {f : Fin b → ℂ} (h : Weak f ε) (x : ℝ) :
    ‖digitMean f x‖ ≤ ε := by
  rw [digitMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < b)]
  exact h x

theorem mean_unit (hb : 0 < b) {f : Fin b → ℂ} (h : Contour.Bounded f) (x : ℝ) :
    ‖digitMean f x‖ ≤ 1 := by
  apply mean_weak hb _ x
  intro y
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, wave_norm, mul_one, one_mul]
  simpa using sum_le_card_nsmul univ (fun i => ‖f i‖) 1 (fun i _ => h i)

abbrev CoreMask (p : Params) (b n : ℕ) := Positions p b n → Fin b → ℂ

def maskCoeff (U : CoreMask p b n) (r : FreqPair) :=
  ∏ i, digitMean (U i) (angle p b n r i)

theorem digit_expand {L : Type*} [Fintype L] [DecidableEq L]
    (f : L → Fin b → ℂ) (x : L → ℝ) :
    (∏ i, digitMean (f i) (x i)) =
      (∑ w : L → Fin b, (∏ i, f i (w i)) * wave (-(∑ i, x i * (w i).val))) /
        (b:ℂ)^(Fintype.card L) := by
  simp only [digitMean, prod_div_distrib, prod_const, card_univ, Fintype.prod_sum,
    prod_mul_distrib, ← sum_neg_distrib, wave_sum]

theorem segment_phase {s : ℕ}
    (h₂ : s+ℓ ≤ width p b n 2) (h₃ : s+ℓ ≤ width p b n 3)
    (r : FreqPair) (y : Readings b ℓ) :
    wave (-(∑ j, angle p b n r (segment h₂ h₃ j) * ((unpackTwin b ℓ y) j).val)) =
      readWave b ℓ s r y := by
  let w := unpackTwin b ℓ y
  have eq : y = (unpackTwin b ℓ).symm w := (Equiv.symm_apply_apply _ _).symm
  change wave (-(∑ j, angle p b n r (segment h₂ h₃ j) * (w j).val)) = _
  conv => rhs; rw [eq]
  rw [Fintype.sum_sum_type,readWave]
  congr 2
  simp only [angle, phaseAt, segment_inl, segment_inr, Sum.elim_inl, Sum.elim_inr,
    unpackTwin, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd, finFunctionFinEquiv_apply, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> rw [pow_add] <;> ring

def maskedBlock (U : CoreMask p b n) (r : FreqPair) (u : Twin ℓ ↪ Positions p b n) :=
  ∏ i ∈ slots u, digitMean (U i) (angle p b n r i)

def maskValue (U : CoreMask p b n) (u : Twin ℓ ↪ Positions p b n) (y : Readings b ℓ) :=
  ∏ j, U (u j) (unpackTwin b ℓ y j)

theorem mask_value_unit {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i))
    (u : Twin ℓ ↪ Positions p b n) (y : Readings b ℓ) : ‖maskValue U u y‖ ≤ 1 := by
  rw [maskValue, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hu _ _)

theorem block_coeff {s : ℕ}
    (h₂ : s+ℓ ≤ width p b n 2) (h₃ : s+ℓ ≤ width p b n 3)
    (U : CoreMask p b n) (r : FreqPair) :
    maskedBlock U r (segment h₂ h₃) =
      (∑ y : Readings b ℓ, maskValue U (segment h₂ h₃) y * readWave b ℓ s r y) /
        (b:ℂ)^(2*ℓ) := by
  rw [maskedBlock, slots, prod_map, digit_expand (fun j => U (segment h₂ h₃ j))
    (fun j => angle p b n r (segment h₂ h₃ j)), twin_card, ← Equiv.sum_comp (unpackTwin b ℓ)]
  simp only [maskValue,segment_phase]


theorem masked_energy (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ) {s : ℕ}
    (h₂ : s+ℓ ≤ width p b n 2) (h₃ : s+ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i)) :
    (∑ r ∈ allFrequencies p b, ‖maskedBlock U r (segment h₂ h₃)‖^2) ≤ 4 := by
  let f := maskValue U (segment h₂ h₃)
  have h := large_sieve_pair hf hb hℓ s f
  have hcap : (∑ y, ‖f y‖^2) ≤ ((↑(b^ℓ:ℕ):ℝ))^2 := by
    have h' := sum_le_card_nsmul univ (fun y => ‖f y‖^2) 1 (fun y _ =>
      pow_le_one₀ (norm_nonneg _) (mask_value_unit hu (segment h₂ h₃) y))
    simpa only [nsmul_eq_mul, mul_one, card_univ, Readings, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul,sq] using h'
  simp only [block_coeff, norm_div, norm_pow, Complex.norm_natCast, div_pow]
  rw [← sum_div, div_le_iff₀ (by positivity : 0 < ((b:ℝ)^(2*ℓ))^2)]
  apply h.trans
  refine (mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ (2*(↑(b^ℓ:ℕ):ℝ))^2)).trans_eq ?_
  rw [Nat.cast_pow, Nat.mul_comm 2 ℓ, pow_mul]
  ring

theorem reserved_masks (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i)) :
    ∃ B : Finset (Positions p b n), B.card = 4*ℓ ∧
      (∑ r ∈ allFrequencies p b, ‖∏ i ∈ B, digitMean (U i) (angle p b n r i)‖) ≤ 4 := by
  have a₂ : 0+ℓ ≤ width p b n 2 := by omega
  have a₃ : 0+ℓ ≤ width p b n 3 := by omega
  have c₂ : ℓ+ℓ ≤ width p b n 2 := by omega
  have c₃ : ℓ+ℓ ≤ width p b n 3 := by omega
  let u := segment a₂ a₃
  let v := segment c₂ c₃
  have dis : Disjoint (slots u) (slots v) := segment_disjoint a₂ a₃ c₂ c₃ (by omega)
  refine ⟨slots u ∪ slots v, ?_, ?_⟩
  · rw [card_union_of_disjoint dis,slots,slots,card_map,card_map,card_univ,twin_card]; omega
  · have h1 : (∑ r ∈ allFrequencies p b, ‖maskedBlock U r u‖^2) ≤ 4 :=
      masked_energy hf hb hℓ a₂ a₃ hu
    have h2 : (∑ r ∈ allFrequencies p b, ‖maskedBlock U r v‖^2) ≤ 4 :=
      masked_energy hf hb hℓ c₂ c₃ hu
    have h : (∑ r ∈ allFrequencies p b,
        2 * (‖maskedBlock U r u‖ * ‖maskedBlock U r v‖)) ≤
        ∑ r ∈ allFrequencies p b, (‖maskedBlock U r u‖^2 + ‖maskedBlock U r v‖^2) := by
      apply sum_le_sum
      intro r _
      nlinarith [sq_nonneg (‖maskedBlock U r u‖ - ‖maskedBlock U r v‖)]
    rw [← mul_sum, sum_add_distrib] at h
    simp only [prod_union dis, norm_mul]
    change (∑ r ∈ allFrequencies p b, ‖maskedBlock U r u‖ * ‖maskedBlock U r v‖) ≤ 4
    linarith

theorem absolute_masks (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i))
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset (Positions p b n)) (hs : ∀ i ∈ S, Weak (U i) ε) :
    (∑ r ∈ allFrequencies p b, ‖maskCoeff U r‖) ≤ 4 * ε^(S.card - 4*ℓ) := by
  obtain ⟨B,hB,cap⟩ := reserved_masks hf hb hℓ h₂ h₃ hu
  apply le_trans _ (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ ε^(S.card-4*ℓ)))
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  let f := fun i => digitMean (U i) (angle p b n r i)
  change ‖∏ i, f i‖ ≤ ‖∏ i ∈ B, f i‖ * _
  rw [← prod_mul_prod_compl B, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  have sub : S \ B ⊆ Bᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  apply (prod_le_prod_of_subset_of_le_one₀ sub (fun _ _ => norm_nonneg _)
    (fun i _ _ => mean_unit (by omega) (hu i) _)).trans
  calc
    _ ≤ ∏ _i ∈ S \ B, ε := prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i hi => mean_weak (by omega) (hs i (mem_sdiff.mp hi).1) _)
    _ ≤ _ := by
      rw [prod_const, ← hB]
      exact pow_le_pow_of_le_one h0 h1 (le_card_sdiff _ _)

theorem absolute_four_blocks (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i)) :
    (∑ r ∈ allFrequencies p b, ‖maskCoeff U r‖) ≤ 4 := by
  simpa only [one_pow,mul_one] using absolute_masks hf hb hℓ h₂ h₃ hu
    zero_le_one le_rfl ∅ (by simp)

end Niceness.Audit.Circle
