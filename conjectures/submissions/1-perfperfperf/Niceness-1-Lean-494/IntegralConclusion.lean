import IntegralJoint

/-!
# Finite and eventual consequences for the coefficient in Joint.Bounds
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint

variable {b : ℕ} {p : Params}

theorem coefficient_of_indicator (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (t : Target b)
    {c : ℝ} (hbig : 3 ≤ c / 3 * b)
    (h : ‖functional p b (indicator (inventory b t))‖ ≤ exp (-(1+c/3)*b)) :
    |factor t * (actual b - projected p b).coeff (index b t)| ≤
      (A b).card * exp (-(b:ℝ)) := by
  have he : Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact even_two.pow_of_ne_zero (by omega)
  rw [functional_eq p hb he (fun _ hn => has_room h0 h1 hf hn), mul_comm |factor t|, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : |factor t| ≤ exp (c / 3 * b) := by
    have h4 : |factor t| ≤ 4 := by cases t <;> norm_num [factor]
    linarith [add_one_le_exp (c / 3 * b)]
  refine (mul_le_mul ha h (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- Parameters are chosen before the size and the target inventory. -/
theorem coefficient_from_masks {c ρ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    ∃ K r lam : ℝ, 1 ≤ K ∧ 0 < r ∧ r ≤ 1 ∧ 0 < lam ∧ lam < ρ ∧
      ∀ R : ℝ, 0 ≤ R → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily,
        N ≤ b → ∀ p : Params, 0 ≤ p.η → p.η ≤ 1/20 →
        ∀ Small : (Fin b → ℂ) → Prop,
        Contour.CommonMask (functional p b) ρ c →
        Contour.ManySmall (functional p b) Small lam (100 + log (4*K)) →
        Approx Small K r R δ → ∀ t : Target b,
        |factor t * (actual b - projected p b).coeff (index b t)| ≤
          (A b).card * exp (-(b:ℝ)) ∧
        5 * |factor t * (actual b - projected p b).coeff (index b t)| ≤ mainTerm b := by
  obtain ⟨K,r,lam,hK,hr,hr1,hlam,hlam',hcont⟩ := contour hc hc1 hρ
  obtain ⟨L,hL⟩ := exists_nat_gt (3/(c/3))
  refine ⟨K,r,lam,hK,hr,hr1,hlam,hlam',?_⟩
  intro R hR
  obtain ⟨δ,hδ,N,hN⟩ := hcont R hR
  refine ⟨δ,hδ,L+N+6,?_⟩
  intro b hf hb p h0 h1 Small hcommon hmany happ t
  have hb' : (L:ℝ) ≤ b := by exact_mod_cast (show L ≤ b by omega)
  have hbig : 3 ≤ c/3 * b := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < c/3)).mp (hL.le.trans hb')
  have ht := hN b (by omega) (functional p b) Small hcommon hmany happ
    (inventory b t) (inventory_exceptional t)
  have ha := coefficient_of_indicator h0 h1 hf (by omega) t hbig ht
  have h6 : (6:ℝ) ≤ b := by exact_mod_cast (show 6 ≤ b by omega)
  exact ⟨ha,(mul_le_mul (by linarith : (5:ℝ) ≤ b-1) ha (abs_nonneg _) (by linarith)).trans
    (error_scale (by omega))⟩

/-- It suffices to approximate masks at each fixed common-mask rate and
at the resulting fixed many-small rate. The mean square bound may depend
on both. -/
def MaskEstimates (p : Params) : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ρ ∧
    ∀ K r lam : ℝ, 1 ≤ K → 0 < r → r ≤ 1 → 0 < lam → lam < ρ →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
        ∀ b ∈ powTwoFamily, N ≤ b → ∃ Small : (Fin b → ℂ) → Prop,
          Contour.CommonMask (functional p b) ρ c ∧
          Contour.ManySmall (functional p b) Small lam (100 + log (4*K)) ∧
          Approx Small K r R δ

theorem discrepancy_of_masks (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (hm : MaskEstimates p) : Joint.Discrepancy p := by
  obtain ⟨c,ρ,hc,hc1,hρ,hmask⟩ := hm
  obtain ⟨K,r,lam,hK,hr,hr1,hlam,hlam',hk⟩ := coefficient_from_masks hc hc1 hρ
  obtain ⟨R,hR,hR'⟩ := hmask K r lam hK hr hr1 hlam hlam'
  obtain ⟨δ,hδ,N,hN⟩ := hk R hR
  obtain ⟨M,hM⟩ := hR' δ hδ
  refine ⟨M+N,?_⟩
  intro b hf hb t
  obtain ⟨Small,hcommon,hmany,happ⟩ := hM b hf (by omega)
  exact (hN b hf (by omega) p h0 h1 Small hcommon hmany happ t).1

end Niceness.Audit.Circle

#print axioms Niceness.Audit.Circle.bound
#print axioms Niceness.Audit.Circle.coefficient_from_masks
#print axioms Niceness.Audit.Circle.discrepancy_of_masks
