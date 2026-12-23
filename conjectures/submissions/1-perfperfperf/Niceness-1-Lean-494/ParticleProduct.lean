import ParticleShift

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {b U : ℕ} {f : I → ℕ → ℂ}

def rawGroup (b : ℕ) (f : I → ℕ → ℂ) (X : I → ℤ → ℝ) (z : ℤ) :=
  ∏ i, get b (f i) (X i z)

theorem cap_prod {u : I → ℂ} (h : ∀ i, ‖u i‖ ≤ 1) (s : Finset I) :
    ‖∏ i ∈ s, u i‖ ≤ 1 := by
  rw [norm_prod]
  simpa using prod_le_prod₀ (s:=s) (fun i _ => norm_nonneg _) (fun i _ => h i)

theorem prod_change {u v : I → ℂ} (h : ∀ i, ‖u i‖ ≤ 1) (k : ∀ i, ‖v i‖ ≤ 1)
    (s : Finset I) : ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i-v i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    rw [prod_insert hs,prod_insert hs,sum_insert hs]
    exact (mul_change (cap_prod h s) (k i)).trans (add_le_add le_rfl ih)

theorem raw_cap (hf : ∀ i j, ‖f i j‖ ≤ 1) (b : ℕ) (X : I → ℤ → ℝ) :
    unitAE (rawGroup b f X) := fun _ => cap_prod (fun i => hf i _) _

theorem soft_cap (hf : ∀ i j, ‖f i j‖ ≤ 1) (bp : 0<b) (up : 0<U) (X : I → ℤ → ℝ) :
    unitAE (smoothGroup (U^4) b f X) :=
  fun _ => cap_prod (fun i => cap (pow_pos up _) bp (hf i) _) _

def boundary (U : ℕ) (x : ℝ) := if edgeAD (1/(U:ℝ)) x then (1:ℝ) else 0

theorem individual (bp : 0<b) (bu : b ≤ U) {w : ℕ → ℂ} (hw : ∀ d, ‖w d‖ ≤ 1) (x : ℝ) :
    ‖get b w x - soft (U^4) b w x‖ ≤ 2*boundary U x + 50/U := by
  unfold boundary
  split
  · have c : ‖get b w x‖ ≤ 1 := hw _
    have e := cap (pow_pos (bp.trans_le bu) 4) bp hw x
    apply (norm_sub_le _ _).trans
    linarith [show (0:ℝ) ≤ 50/U by positivity]
  · rw [norm_sub_rev,mul_zero,zero_add]
    exact error bp bu (by assumption) hw

theorem group_error (bp : 0<b) (bu : b ≤ U) (hf : ∀ i j, ‖f i j‖ ≤ 1)
    (R : ℕ) (X : I → ℤ → ℝ) :
    gap R (rawGroup b f X) (smoothGroup (U^4) b f X) ≤
      ∑ i, ∑ z ∈ range R, (2*boundary U (X i z) + 50/U) := by
  unfold gap
  rw [sum_comm (s:=univ)]
  apply sum_le_sum
  intro z _
  unfold rawGroup smoothGroup
  refine (prod_change (fun _ => hf _ _) (fun i => cap (pow_pos (bp.trans_le bu) _) bp (hf i) _) _).trans ?_
  exact sum_le_sum (fun i _ => individual bp bu (hf i) (X i z))

end Niceness.Audit.Particle
