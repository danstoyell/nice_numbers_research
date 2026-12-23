import UpperCoefficient
import UpperWindow

/-! # Small weighted boundary sets for square and cube windows -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

variable {R P W c D k H : ℕ}

def Rim (R P W c p : ℕ) (x : ℕ → ℝ) := ∀ k : ℕ, 0 < k → k ≤ R →
    ‖weightedAC (modes R) W (phaseDiff R P c p) (fun i => k*x i)‖ ≤ W/(R:ℝ)^2

namespace Cell

theorem transfer (h : Cell R P W c) (p : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j : ℤ, |j| < modes R →
      ‖∑ i ∈ range W, turnZ (j * phaseDiff R P c p i + f i)‖ ≤ charge R W) :
    ‖weightedAC (modes R) W (phaseDiff R P c p) f‖ ≤ W/(R:ℝ)^2 := by
  have hh (j : ℤ) (hj : |j| < modes R) :
      ‖(∑ i ∈ range W, turnZ (j * phaseDiff R P c p i + f i))-
        (if j = 0 then (0:ℂ) else 0)‖ ≤ charge R W := by
    simp only [ite_self,sub_zero]
    exact hf j hj
  have hb := transferAC h.jp W (phaseDiff R P c p) f 0 hh
  rw [sub_zero] at hb
  exact hb.trans h.cost_ok

theorem square (h : Cell R P W c) (hc : R ≤ c) (hd : squareRange R P D)
    (p : ℕ) (x : ℝ) : Rim R P W c p (fun i => ((i:ℝ)+x)^2/D) := by
  intro k hk hu
  apply h.transfer
  intro j hj
  obtain ⟨u,v,hv⟩ := h.phase_id p j
  apply le_trans _ (h.quad (h.sum_lo hc hd hk hu j) (h.sum_hi hd.1 hu hj.le)
    (u+2*k*x/D) (v+k*x^2/D))
  apply le_of_eq
  apply congrArg Norm.norm
  apply sum_congr rfl
  intro i _
  rw [hv]
  apply congrArg turnZ
  ring

theorem cubic (h : Cell R P W c) (hd : cubeRange R P D)
    (p : ℕ) (x : ℝ) : Rim R P W c p (fun i => ((i:ℝ)+x)^3/D) := by
  intro k hk hu
  apply h.transfer
  intro j _
  obtain ⟨u,v,hv⟩ := h.phase_id p j
  have hhi : k/(D:ℝ) ≤ cap R P :=
    (h.ratio_le hd.1 hu).trans (div_le_div_of_nonneg_right (h.grow' (by decide)) (by positivity))
  apply le_trans _ (h.cube (h.high_lo hd hk) hhi (freq P c j+3*k*x/D)
    (u+3*k*x^2/D) (v+k*x^3/D))
  apply le_of_eq
  apply congrArg Norm.norm
  apply sum_congr rfl
  intro i _
  rw [hv]
  apply congrArg turnZ
  ring

theorem edge_bound (h : Cell R P W c) {p : ℕ} {x : ℕ → ℝ}
    (hx : Rim R P W c p x) {ε : ℝ}
    (hp : 0 < H) (hu : H ≤ R) (he : 32*H*ε ≤ 1) :
    ∑ i ∈ (range W).filter (fun i => edgeAD ε (x i)), weight R P c p i ≤ 12*W/(H:ℝ) := by
  have hh : (H:ℝ) ≤ (R:ℝ)^2 :=
    (Nat.cast_le.mpr hu).trans (le_self_pow₀ h.r1 (by decide))
  have he' : (H:ℝ) * (W/(R:ℝ)^2) ≤ W := by
    have rp := h.rp
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  apply (boundaryAC hp (phaseDiff R P c p) x (modes R) W (by positivity : (0:ℝ) ≤ W/(R:ℝ)^2)
    (fun k hk hu' => hx k hk (hu'.le.trans hu)) _ (filter_subset _ _) ?_).trans
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hm := h.mass p
    unfold weight at hm
    linarith
  intro i hi
  obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
  exact ⟨z,(mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 32*H)).trans he⟩

end Cell
end Niceness.Audit.Upper
