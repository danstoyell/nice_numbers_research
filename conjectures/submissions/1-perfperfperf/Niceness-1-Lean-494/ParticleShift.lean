import ParticleGap

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
variable {H : ℕ} {F G : ℤ → ℂ}

def Steps (H : ℕ) (ps : List LawAE) := ∀ p ∈ ps, ∀ u ∈ p.support, |u| ≤ (H:ℤ)

theorem compare (R : ℕ) (α : ℝ) (a : ℤ) (hf : unitAE F) (hg : unitAE G)
    {ps : List LawAE} (hs : Steps H ps) :
    sparse R α a ps F ≤ sparse R α a ps G + 2^ps.length*(gap R F G + 8*H)/R := by
  induction ps generalizing F G with
  | nil =>
    refine (base_gap R α a F G).trans (add_le_add le_rfl ?_)
    simp only [List.length_nil,pow_zero,one_mul]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)
  | cons p ps ih =>
    simp only [sparse,atEnd,List.length_cons]
    generalize e : (2:ℝ)^(ps.length+1)*(gap R F G + 8*H)/R = d
    rw [← p.const d,← p.add]
    apply p.mono
    intro u v hu hv
    refine (ih (hf.pair (u,v)) (hg.pair (u,v))
      (fun q hq => hs q (List.mem_cons_of_mem _ hq))).trans (add_le_add le_rfl ?_)
    rw [← e,pow_succ]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [pair_gap hf hg R (hs p (by simp) u hu) (hs p (by simp) v hv)]

end Niceness.Audit.Particle
