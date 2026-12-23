import PermMasks

/-!
# The real kernel on arbitrary complex masks
A cosine averages the two signs of a character. We use the absolute estimate
for the given masks and for their conjugates.
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Joint Joint.Perm
open scoped ComplexConjugate

variable {p : Params} {b n ℓ : ℕ} {ε : ℝ}

def coreValue (U : CoreMask p b n) (w : Positions p b n → Fin b) :=
  ∏ i, U i (w i)

def complexWeight (p : Params) (b n : ℕ) (z : ℕ × ℕ) :=
  (∑ r ∈ allFrequencies p b, wave (phasePair r (center p b n)) * wave (-phasePair r z)) /
    (b:ℂ) ^ (Fintype.card (Positions p b n))

theorem real_weight (p : Params) (b n : ℕ) (z : ℕ × ℕ) :
    weight p b n z = (complexWeight p b n z).re := by
  have eq : Fintype.card (Positions p b n) = width p b n 2 + width p b n 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  unfold weight kernel complexWeight allFrequencies
  rw [eq, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.re_sum,sum_product]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  exact term_wave (center p b n) z (u,v)

def complexProjection (U : CoreMask p b n) :=
  ∑ w : Positions p b n → Fin b, complexWeight p b n (asPair p b n w) * coreValue U w

theorem complex_expansion (U : CoreMask p b n) :
    complexProjection U =
      ∑ r ∈ allFrequencies p b, wave (phasePair r (center p b n)) * maskCoeff U r := by
  unfold complexProjection complexWeight maskCoeff
  simp only [div_mul_eq_mul_div, sum_mul, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [digit_expand U (angle p b n r), ← mul_div_assoc, mul_sum, sum_div]
  apply sum_congr rfl
  intro w _
  rw [phase_pair_sum]
  unfold coreValue angle
  ring

theorem complex_projection_bound (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i))
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset (Positions p b n)) (hs : ∀ i ∈ S, Weak (U i) ε) :
    ‖complexProjection U‖ ≤ 4 * ε^(S.card - 4*ℓ) := by
  rw [complex_expansion]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,wave_norm,one_mul]
  exact absolute_masks hf hb hℓ h₂ h₃ hu h0 h1 S hs

def conjugateMasks (U : CoreMask p b n) : CoreMask p b n := fun i d => conj (U i d)

theorem conjugate_weak {f : Fin b → ℂ} (hf : Weak f ε) : Weak (fun d => conj (f d)) ε := by
  intro x
  have eq : (∑ d, conj (f d) * wave (-(x*d.val))) =
      conj (∑ d, f d * wave (-((-x)*d.val))) := by
    simp only [map_sum,map_mul,wave_star,neg_neg,neg_mul]
  rw [eq, Complex.norm_conj]
  exact hf _

theorem real_projection (U : CoreMask p b n) :
    2 * (∑ w : Positions p b n → Fin b,
      (weight p b n (asPair p b n w):ℂ) * coreValue U w) =
    complexProjection U + conj (complexProjection (conjugateMasks U)) := by
  unfold complexProjection
  rw [map_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro w _
  have eq (x : ℂ) : 2 * (x.re:ℂ) = x + conj x := by
    apply Complex.ext <;> simp; ring
  rw [real_weight, ← mul_assoc, eq, map_mul]
  simp only [coreValue,conjugateMasks,map_prod,starRingEnd_self_apply,add_mul]

theorem real_projection_bound (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i))
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset (Positions p b n)) (hs : ∀ i ∈ S, Weak (U i) ε) :
    ‖∑ w : Positions p b n → Fin b,
      (weight p b n (asPair p b n w):ℂ) * coreValue U w‖ ≤ 4 * ε^(S.card - 4*ℓ) := by
  have huv : ∀ i, Contour.Bounded (conjugateMasks U i) := by
    intro i d
    rw [conjugateMasks,Complex.norm_conj]
    exact hu i _
  have hA := complex_projection_bound hf hb hℓ h₂ h₃ hu h0 h1 S hs
  have hB := complex_projection_bound hf hb hℓ h₂ h₃ huv h0 h1 S
    (fun i hi => conjugate_weak (hs i hi))
  have h := norm_add_le (complexProjection U) (conj (complexProjection (conjugateMasks U)))
  rw [← real_projection U, norm_mul, Complex.norm_ofNat, Complex.norm_conj] at h
  linarith

theorem projected_mask_bound (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    {U : CoreMask p b n} (hu : ∀ i, Contour.Bounded (U i))
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : Finset (Positions p b n)) (hs : ∀ i ∈ S, Weak (U i) ε)
    {c : ℂ} (hc : ‖c‖ ≤ 1) {f : ℕ × ℕ → ℂ}
    (h : ∀ z : Fin (b^width p b n 2) × Fin (b^width p b n 3),
      f (z.1.val,z.2.val) = c * coreValue U (unpack p b n z)) :
    ‖∑ z ∈ strings p b n, (weight p b n z:ℂ) * f z‖ ≤ 4 * ε^(S.card - 4*ℓ) := by
  have eq : (∑ z ∈ strings p b n, (weight p b n z:ℂ) * f z) =
      c * ∑ w : Positions p b n → Fin b,
        (weight p b n (asPair p b n w):ℂ) * coreValue U w := by
    rw [← Equiv.sum_comp (unpack p b n), mul_sum]
    unfold strings
    rw [sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp only [asPair,Equiv.symm_apply_apply]
    rw [h (i,j),mul_left_comm]
  rw [eq,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
    (real_projection_bound hf hb hℓ h₂ h₃ hu h0 h1 S hs)

end Niceness.Audit.Circle
