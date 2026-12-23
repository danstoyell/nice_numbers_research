import IntegralProducts

/-!
# The near-character part of the common-mask argument

The threshold for distance is fixed by the many-small estimate first.
No minimizing character is needed because the split uses a strict ball.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint
open scoped BigOperators

variable {b : ℕ}

def Phased (χ : Fin b → ℂ) : Prop :=
  ∃ (ξ : ℂ) (β : ℝ), ‖ξ‖ = 1 ∧ ∀ i, χ i = ξ * Complex.exp (((β*i.val : ℝ) : ℂ)*Complex.I)

theorem phased_norm {χ : Fin b → ℂ} (h : Phased χ) (i : Fin b) : ‖χ i‖ = 1 := by
  obtain ⟨ξ,β,hξ,hχ⟩ := h
  rw [hχ, norm_mul, hξ, Complex.norm_exp]
  simp

def Far (u : Fin b → ℂ) (ζ : ℝ) : Prop :=
  ∀ χ, Phased χ → b * ζ^2 ≤ ∑ i, ‖u i - χ i‖^2

variable [NeZero b]

theorem small_of_square {t : ℕ} {d : ℝ} (hd : 0 < d)
    {w : Fin b → ℂ} (hw : Contour.Bounded w)
    (hsq : ∑ i, ‖w i‖^2 ≤ b * (cutoff t d)^2) : Uniform t d w := by
  intro j hj hjt
  have hs : 0 < cutoff t d := by unfold cutoff; positivity
  have hm : 𝔼 i, ‖w i‖ ≤ cutoff t d := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity), mul_comm]
    apply to_mean_error _ hs
    simpa using hsq
  have hc : Dual.cubePower j w ≤ cutoff t d := by
    rw [Dual.cubePower, Dual.dual_identity, Complex.re_expect]
    apply le_trans _ hm
    apply expect_le_expect
    intro i _
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Dual.dual_bound j hw i)
  have hpow : cutoff t d ≤ d^(2^j) :=
    (pow_le_pow_of_le_one (by positivity : 0 ≤ min d 1) (min_le_right _ _)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hjt)).trans
      (pow_le_pow_left₀ (by positivity) (min_le_left _ _) _)
  by_contra! h
  have he := pow_lt_pow_left₀ h hd.le (by positivity : (2:ℕ)^j ≠ 0)
  rw [Dual.gowersNorm_pow (by omega)] at he
  exact (hc.trans hpow).not_gt he

theorem near_decomposition {t : ℕ} {d : ℝ} (hd : 0 < d)
    {u : Fin b → ℂ} (hu : Contour.Bounded u)
    (hne : ¬ Far u (2*cutoff t d)) :
    ∃ χ w, Contour.Bounded χ ∧ Phased χ ∧ Contour.Bounded w ∧ Uniform t d w ∧
      ∀ i, u i = χ i + 2*w i := by
  unfold Far at hne
  push Not at hne
  obtain ⟨χ,hχ,hdist⟩ := hne
  have hb : Contour.Bounded χ := fun i => (phased_norm hχ i).le
  have hw : Contour.Bounded (Dual.half (u-χ)) := Dual.half_residual_bound hu hb
  refine ⟨χ,Dual.half (u-χ),hb,hχ,hw,small_of_square hd hw ?_,?_⟩
  · simp only [Dual.half, Pi.sub_apply, norm_div, Complex.norm_ofNat, div_pow, ← sum_div]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · intro i
    rw [Dual.half, Pi.sub_apply]
    ring

def SparseEstimate (p : Params) (ρ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b →
    Contour.SparseComparison (functional p b) Phased ρ

def FarEstimate (p : Params) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∃ N : ℕ,
    ∀ b ∈ powTwoFamily, N ≤ b → ∀ u : Fin b → ℂ, Contour.Bounded u → Far u ζ →
      ∀ f : Fin b → Fin b → ℂ, (∀ i, Contour.Bounded (f i)) →
      ∀ T : Finset (Fin b), (T.card : ℝ) ≤ ρ*b → (∀ i ∉ T, f i = u) →
        ‖functional p b (Contour.wordProduct f)‖ ≤ exp (-c*b)

theorem common_of_character {p : Params} {ρ : ℝ} (hρ : 0 < ρ)
    (hsparse : SparseEstimate p ρ) (hfar : FarEstimate p) (hmany : ManyEstimates p) :
    CommonEstimate p := by
  obtain ⟨S,hS⟩ := hsparse
  obtain ⟨t,d,hd,M,hM⟩ := hmany (ρ/2) 100 (by positivity) (by norm_num)
  have hcut : 0 < cutoff t d := by unfold cutoff; positivity
  obtain ⟨ρ',c,hρ',hc,F,hF⟩ := hfar (2*cutoff t d) (by positivity)
  refine ⟨min c 1,min ρ' (ρ/2),lt_min hc zero_lt_one,min_le_right _ _,
    lt_min hρ' (by positivity),S+M+F+1,?_⟩
  intro b hb hn
  let : NeZero b := ⟨by omega⟩
  apply Contour.common_of_split (min_le_right _ _) (min_le_right _ _)
    (hS b hb (by omega)) (hM b hb (by omega))
  intro u hu
  by_cases h : Far u (2*cutoff t d)
  · right
    intro f hf T hT hfu
    have hsize := hT.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg b))
    refine (hF b hb (by omega) u hu h f hf T hsize hfu).trans ?_
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (Nat.cast_nonneg _))
  · exact Or.inl (near_decomposition hd hu h)

theorem discrepancy_of_character {p : Params} (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : SparseEstimate p ρ) (hf : FarEstimate p) (hm : ManyEstimates p) :
    Joint.Discrepancy p :=
  discrepancy_of_products h0 h1 (common_of_character hρ hs hf hm) hm

end Niceness.Audit.Circle

#print axioms Niceness.Audit.Circle.discrepancy_of_character
