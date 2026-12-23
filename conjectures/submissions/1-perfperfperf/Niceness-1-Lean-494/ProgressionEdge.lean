import UpperArc

/-! # Boundary estimates for unweighted translated powers -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {R P D j d : ℕ} {τ : ℝ} {f : ℕ → ℝ}

def edgeSet (K : ℕ) (τ : ℝ) (f : ℕ → ℝ) :=
  (range K).filter fun i => edgeAD τ (f i)

theorem edge {K : ℕ} (rp : 0 < R) (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128)
    (h : ∀ d : ℕ, 0<d → d≤R → ‖∑ i ∈ range K, turnZ (d * f i)‖ ≤ (K:ℝ)/R) :
    ((edgeSet K τ f).card:ℝ) ≤ 1024*τ*K := by
  obtain ⟨H,hp,hr,he,hd⟩ := Upper.arc_order rp ht hu
  have fe : fejAB 1 0 = 1 := by simp [fejAB,turnZ]
  have hz (d : ℕ) (dp : 0 < d) (dh : d < H) :
      ‖weightedAC 1 K (fun _ => 0) (fun i => d*f i)‖ ≤ (K:ℝ)/R := by
    simpa only [weightedAC,fe,Complex.ofReal_one,one_mul] using h d dp (dh.le.trans hr)
  have a := boundaryAC hp _ f 1 K (by positivity) hz (edgeSet K τ f) (filter_subset _ _)
    (by
      intro i hi
      obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
      exact ⟨k,(mul_le_mul_of_nonneg_left (show |f i-k| ≤ 2*τ by linarith [abs_nonneg (f i-k)])
        (by positivity)).trans he⟩)
  simp only [fe,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  apply a.trans
  rw [div_le_iff₀ (by positivity)]
  have b : (H:ℝ)*(K/R) ≤ K := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) K)]
end Niceness.Audit.Progression
