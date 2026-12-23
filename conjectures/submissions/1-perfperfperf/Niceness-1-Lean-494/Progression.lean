import ProgressionAlign
import ProgressionTag

/-! # Centered dilations with a dense subset of one interval -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {K L W H : ℕ} [NeZero K] {α β τ : ℝ}

def Seeds (K L : ℕ) (τ : ℝ) (p : LawAE) : Prop :=
  ∃ f : ℕ × ℕ → ℤ, p = law (nonempty K L τ) f

theorem centered (wp : 0 < W) (hp : 0 < H)
    (large : 256 ≤ L) (kl : K ≤ L) (wl : W ≤ L)
    (tp : 0 < τ) (tu : τ ≤ 1) (test : alternativesAF H (L^2) K W α β) :
    ∃ q : LinkAE (ZMod K), readyAF (K*L*H) α β (τ/(16*K)) (τ/W) q ∧
      q.D = 64/τ ∧ Spread (K*L) τ q.p ∧ Seeds K L τ q.p := by
  have kp := NeZero.pos K
  have lp : 0 < L := by omega
  obtain ⟨upper,t,h⟩ := choose_step kp wp hp large kl wl test
  let f := shift K L upper t
  let g := tagAF K (τ/(16*K)) α
  have ht : 2*(τ/(16*K))*K < 1 := by field_simp; linarith
  have a (u) (hu : u ∈ grid K L τ) : g (f u) = (u.1:ZMod K) := by
    simpa only [Int.cast_natCast] using tag_eqAF kp ht (h.aligned kp lp tp hu)
  refine ⟨link tp tu a,?_,rfl,spread tp tu kp lp upper t,⟨f,rfl⟩⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  have hv := (mem_product.mp hu).1
  have hl := side_lt tp tu kp hv
  have hr : 2*u.1 ≤ K := by
    have := mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (α:=ℝ) K)
    exact_mod_cast (show 2*(u.1:ℝ) ≤ K by linarith [side_bound tp hv])
  have he : repAF (g (f u)) = u.1 := by
    simp [a u hu,repAF,ZMod.val_natCast,Nat.mod_eq_of_lt hl,hr]
  refine ⟨?_,?_,h.frozen kp wp lp tp hu⟩
  · unfold f shift
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (code_lt tp tu kp lp hu upper).le h.size
  · change alignedAF K _ α (f u) (repAF (g (f u)))
    rw [he]
    exact h.aligned kp lp tp hu

end Niceness.Audit.Progression

#print axioms Niceness.Audit.Progression.centered
