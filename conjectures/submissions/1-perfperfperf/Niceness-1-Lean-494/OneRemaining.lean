import MixingTheorem
import LowComplete
import FiniteBound
import IntegralCharacter

/-!
# The main-term calculation for both inventories

This file closes the two main-term inputs, at the fixed precision needed by
Niceness.conj1. The coefficient estimate is an explicit remaining hypothesis.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Finset

def FixedError (p : Params) : Prop :=
  ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∀ t : Target b,
    5 * |factor t * (actual b - projected p b).coeff (index b t)| ≤ mainTerm b

theorem fixed_of_discrepancy {p : Params} (h : Discrepancy p) : FixedError p := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+6,?_⟩
  intro b hf hb t
  have hu : (6:ℝ) ≤ b := by exact_mod_cast (by omega : 6 ≤ b)
  exact (mul_le_mul (by linarith : (5:ℝ) ≤ b-1) (hB b hf (by omega) t)
    (abs_nonneg _) (by linarith)).trans (error_scale (by omega))

theorem all_but_coefficient (C : ℝ) (hC : 1 ≤ C) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/20 ∧
      ∀ p : Params, p.C₀ = C → 0 < p.η → p.η ≤ η₀ →
      FixedError p → Niceness.conj1 := by
  obtain ⟨η₀,hη,h20,hM⟩ := mixing_exponential C hC
  refine ⟨η₀,hη,h20,?_⟩
  intro p hp h0 h1 herr
  obtain ⟨B,hB⟩ := herr
  obtain ⟨M,hm⟩ := hM p hp h0.le h1 (1/5) (by norm_num)
  obtain ⟨E,he⟩ := Low.eventual_exterior h0 (h1.trans h20)
  apply fixed_accuracy
  refine ⟨B+M+E,?_⟩
  intro b hf hb t
  refine ⟨p,h0.le,h1.trans h20,hB b hf (by omega) t,?_,he b hf (by omega) t⟩
  intro n hn hz
  linarith [hm b hf (by omega) n hn t hz]

def Achievable (P : Params → Prop) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ η₀ : ℝ, 0 < η₀ → ∃ p, p.C₀ = C ∧ 0 < p.η ∧ p.η ≤ η₀ ∧ P p

theorem of_coefficient (h : Achievable FixedError) : Niceness.conj1 := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨η₀,hη,_,hmain⟩ := all_but_coefficient C hC
  obtain ⟨p,hp,h0,h1,he⟩ := h η₀ hη
  exact hmain p hp h0 h1 he

open Niceness.Audit.Circle in
theorem of_product_estimates (h : Achievable fun p =>
    (∃ ρ : ℝ, 0 < ρ ∧ SparseEstimate p ρ) ∧ FarEstimate p ∧ ManyEstimates p) :
    Niceness.conj1 := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨η₀,hη,h20,hmain⟩ := all_but_coefficient C hC
  obtain ⟨p,hp,h0,h1,⟨ρ,hρ,hs⟩,hf,hm⟩ := h η₀ hη
  exact hmain p hp h0 h1 (fixed_of_discrepancy
    (discrepancy_of_character h0.le (h1.trans h20) hρ hs hf hm))

end Niceness.Audit.Joint
#print axioms Niceness.Audit.Joint.of_coefficient
#print axioms Niceness.Audit.Joint.of_product_estimates
