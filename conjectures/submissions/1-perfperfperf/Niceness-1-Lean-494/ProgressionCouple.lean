import ProgressionAverage
import ProgressionWindow

/-! # Coupling the target to the finite word grid -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {K M : ℕ} [NeZero K] [NeZero M]

theorem couple (j : ZMod K →+ ZMod M) (x : ℤ →+ ZMod M) (l : List (LinkAE (ZMod K)))
    {A T : ZMod M → ℂ} (ha : boundedAE A) (ht : boundedAE T)
    {e : ℝ} (he : 0 ≤ e) (hal : alignedAE j (incAE x) l T e) :
    center x (l.map LinkAE.p) A ≤
      (∑ z, (1/(Fintype.card (ZMod M):ℝ))*corrAE l (sliceAE j T z)) +
      2^l.length*(gapAE A T/Fintype.card (ZMod M)+l.length*e) := by
  induction l generalizing A T e with
  | nil =>
    simp only [List.length_nil,List.map_nil,center,corrAE,pow_zero,one_mul,
      Nat.cast_zero,zero_mul,add_zero]
    exact (mean_gapAE A T).trans (add_le_add (slicesAE j T) le_rfl)
  | cons q l ih =>
    simp only [List.map_cons,center,corrAE]
    rw [← q.p.sum]
    rw [← q.p.const ((2:ℝ)^(q::l).length * (gapAE A T/Fintype.card (ZMod M) +
      (q::l).length*e)), ← q.p.add]
    apply q.p.mono
    intro h k hh hk
    let u : ShiftAE := (h,k)
    let d := j (q.delta u)
    have al : alignedAE j (incAE x) l (diffAE d T) (2*e) := by
      intro r hr i hi m hm
      have h1 := div_le_div_of_nonneg_right
        (offset_diffAE ht (incAE x (i,m)) (j (r.delta (i,m))) d)
        (by positivity : (0:ℝ) ≤ Fintype.card (ZMod M))
      rw [mul_div_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (hal r (List.mem_cons_of_mem q hr) i hi m hm) (by norm_num))
    apply (ih (ha.diff (incAE x u)) (ht.diff d) (by positivity) al).trans
    unfold d
    rw [slice_diffAE]
    apply add_le_add le_rfl
    have z := div_le_div_of_nonneg_right (gap_diffAE ha ht (incAE x u) d)
      (by positivity : (0:ℝ) ≤ Fintype.card (ZMod M))
    rw [add_div,mul_div_assoc] at z
    have a1 : offsetAE T (incAE x u) d / Fintype.card (ZMod M) ≤ e :=
      hal q (by simp) h hh k hk
    simp only [List.length_cons,pow_succ,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left
      (add_le_add (z.trans (add_le_add le_rfl a1)) le_rfl) (by positivity : (0:ℝ)≤2^l.length)).trans
    linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2^l.length) he]

end Niceness.Audit.Progression
