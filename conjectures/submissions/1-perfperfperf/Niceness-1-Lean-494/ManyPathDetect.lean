import ManyPhaseBox

/-! # Detection after all centered shifts, with no dependence on progression bases -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl Progression AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {I : Type} [Fintype I] {K H β P : ℝ} {R : ℕ}
  {A B C : I → ℝ} {ps : List LawAE}

def pathCost (s : ℕ) := prices 302 (2*s)

def integrated (R : ℕ) (β P : ℝ) (A B C : I → ℝ) (ps : List LawAE) (w : I → Path ps.length) :=
  pathAvg ps fun us => sparseMean R β P A B C (fun i => offset (w i) us)

theorem price_lo (n m : ℕ) : 2^n*m ≤ prices m n := by
  induction n with
  | zero => simp [prices]
  | succ n ih =>
    rw [prices,pow_succ',mul_assoc]
    unfold price
    omega

theorem integrated_cap (hk : 0 < K) (hs : ∀ p ∈ ps, Ready K H p)
    (w : I → Path ps.length) : integrated R β P A B C ps w ≤ 1 := by
  obtain ⟨l,_,_,hr⟩ := path_route hk hs w
  have h := (hr (sparseMean R β P A B C) 0).trans_le (route_cap (sparse_cap _ _ _ _ _ _) l 0)
  simpa only [zero_add,integrated] using h

theorem integrated_detect (hk : 100 ≤ K) (hR : K^(pathCost ps.length) ≤ R)
    (hs : ∀ p ∈ ps, Ready K (K^(pathCost ps.length)) p)
    {w : I → Path ps.length} (h : 1 ≤ K * integrated R β P A B C ps w) :
    Detected (K^(pathCost ps.length)) (1/(R:ℝ)) (sparseLinear β P A B C 0) := by
  have kp : 0 < K := by linarith
  have rp : 0 < (R:ℝ) := (pow_pos kp _).trans_le hR
  obtain ⟨l,hl,hd,he⟩ := path_route kp hs w
  have hroute : 1 ≤ K * route (sparseMean R β P A B C) l 0 := by
    rw [←he]
    simpa only [zero_add,integrated] using h
  unfold pathCost at hR hd ⊢
  rw [←hl] at hR hd ⊢
  apply route_detect hk (by positivity) _ hd (sparse_along β P A B C)
    (sparse_cap R β P A B C) _ hroute
  · rw [←mul_div_assoc,mul_one,div_le_one rp]
    exact hR
  · intro t ht
    apply sparse_detect (bigpower hk (show 1 ≤ 2^l.length by exact one_le_pow₀ (by decide))) _ ht
    rw [←pow_mul]
    exact (grow hk (price_lo _ _)).trans hR

end Niceness.Audit.Many
