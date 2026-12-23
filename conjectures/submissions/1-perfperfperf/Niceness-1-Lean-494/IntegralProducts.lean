import IntegralCover

/-!
# Closing the analytic coefficient argument from the two product estimates
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint

/-- For each fixed order and threshold the mean-square bound is chosen
before the required exponential rate of the approximating family. -/
theorem uniform_approx (t : ℕ) {d K r : ℝ} (hd : 0 < d) (hK : 0 < K) (hr : 0 ≤ r) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b], Approx (Uniform (b := b) t d) K r R ε := by
  let θ := K * cutoff t d
  have hs : 0 < cutoff t d := by unfold cutoff; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (K*(K/θ+1)*2/θ)
  have hT' : K*(K/θ+1) < (T:ℝ)*θ/2 := by linarith [(div_lt_iff₀ hθ).mp hT]
  refine ⟨(T:ℝ)^2, sq_nonneg _, ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := dual_cover t (δ := cutoff t d/2) (ε := ε/(T+1:ℝ))
    (by positivity) (by positivity)
  refine ⟨N,?_⟩
  intro b hb hn inst
  obtain ⟨A,ha,hsize⟩ := hN b hb hn
  apply detector_approx hK hr hθ (NeZero.pos b) ha.zero ha.bounded (cover_detector hd hK ha) hT'
  have he : log A.card * ((T:ℝ)+1) ≤ ε*b := by
    rw [div_mul_eq_mul_div] at hsize
    exact (le_div_iff₀ (by positivity)).mp hsize
  have hc : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨0,ha.zero⟩)
  linarith [log_nonneg hc]

/-- The common-mask estimate fixes all parameters needed in the
many-small estimate. No mask approximation or coefficient estimate
remains in the hypotheses. -/
theorem coefficient_from_products {c ρ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    ∃ lam rate : ℝ, 0 < lam ∧ lam < ρ ∧ 0 < rate ∧
      ∀ t : ℕ, ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b →
        ∀ [NeZero b], ∀ p : Params, 0 ≤ p.η → p.η ≤ 1/20 →
        Contour.CommonMask (functional p b) ρ c →
        Contour.ManySmall (functional p b) (Uniform t d) lam rate →
        ∀ u : Target b,
        |factor u * (actual b - projected p b).coeff (index b u)| ≤ (A b).card * exp (-(b:ℝ)) ∧
        5 * |factor u * (actual b - projected p b).coeff (index b u)| ≤ mainTerm b := by
  obtain ⟨K,r,lam,hK,hr,_,hlam,hlam',hk⟩ := coefficient_from_masks hc hc1 hρ
  have hrate : 0 < 100+log (4*K) := by linarith [log_nonneg (by linarith : 1 ≤ 4*K)]
  refine ⟨lam,100+log (4*K),hlam,hlam',hrate,?_⟩
  intro t d hd
  obtain ⟨R,hR,hR'⟩ := uniform_approx t hd (zero_lt_one.trans_le hK) hr.le
  obtain ⟨δ,hδ,N,hN⟩ := hk R hR
  obtain ⟨M,hM⟩ := hR' δ hδ
  refine ⟨N+M,?_⟩
  intro b hb hn inst p h0 h1 hcommon hmany
  exact hN b hb (by omega) p h0 h1 (Uniform t d) hcommon hmany (hM b hb (by omega))

def ManyEstimates (p : Params) : Prop :=
  ∀ lam rate : ℝ, 0 < lam → 0 < rate →
    ∃ t : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      Contour.ManySmall (functional p b) (Uniform t d) lam rate

def CommonEstimate (p : Params) : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ρ ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b →
    Contour.CommonMask (functional p b) ρ c

theorem discrepancy_of_products {p : Params} (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (hc : CommonEstimate p) (hm : ManyEstimates p) : Joint.Discrepancy p := by
  obtain ⟨c,ρ,hc,hc1,hρ,C,hC⟩ := hc
  obtain ⟨lam,rate,hl,_,hr,h⟩ := coefficient_from_products hc hc1 hρ
  obtain ⟨t,d,hd,M,hM⟩ := hm lam rate hl hr
  obtain ⟨N,hN⟩ := h t d hd
  refine ⟨C+M+N+1,?_⟩
  intro b hb hn u
  let : NeZero b := ⟨by omega⟩
  exact (hN b hb (by omega) p h0 h1 (hC b hb (by omega)) (hM b hb (by omega)) u).1

end Niceness.Audit.Circle

#print axioms Niceness.Audit.Circle.dual_cover
#print axioms Niceness.Audit.Circle.uniform_approx
#print axioms Niceness.Audit.Circle.coefficient_from_products
#print axioms Niceness.Audit.Circle.discrepancy_of_products
