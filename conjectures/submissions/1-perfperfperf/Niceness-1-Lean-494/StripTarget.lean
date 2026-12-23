import StripBlock

/-! # Coding the target by its exclusive top T -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Progression
open scoped Classical

variable {K D T : ℕ} [NeZero K] [NeZero T] {f : ZMod K → ℂ}

def target (j D : ℕ) (hf : boundedAE f) : Block where
  start := D
  width := K
  degree := j
  weight := fun i => f i
  cap := fun i => hf i

omit [NeZero K] in
theorem label (X z : ℤ) (p : ℝ) :
    wordAG f p (slopeAF T X z) = f ((⌊K*((X:ℝ)/T)*z+p⌋:ℤ):ZMod K) := by
  let y := slopeAF T X z
  have tp := NeZero.pos T
  have e : (T:ℤ) ∣ (y.val:ℤ)-z*X := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [y,slopeAF]
  obtain ⟨m,hm⟩ := e
  have he : (y.val:ℝ)-z*(X:ℝ) = T*(m:ℝ) := by exact_mod_cast hm
  have g : (y.val:ℝ)*K/T+p = K*((X:ℝ)/T)*z+p+((m*K:ℤ):ℝ) := by
    rw [show (y.val:ℝ) = z*(X:ℝ)+T*m by linarith]
    push_cast; field_simp; ring
  change f ((⌊(y.val:ℝ)*K/T+p⌋:ℤ):ZMod K) = _
  rw [g,Int.floor_add_intCast]
  simp

omit [NeZero K] in
theorem target_word (hd : T=K*D) (hf : boundedAE f) (j P x : ℕ) (z : ℤ) :
    wordAG f (intercept j D x) (slopeAF T (numerator j P x) z) =
    ((target j D hf).win P x).val z := by
  rw [label]
  simp only [WindowAD.val,Block.win,Block.beta,Block.top,target,hd,floorAD]
  rw [Int.emod_def]
  simp

end Niceness.Audit.Strip
