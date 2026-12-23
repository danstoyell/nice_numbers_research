import ManyLinear
import AuxShiftLaws

/-! # Dense one-dimensional shift laws

A uniform sample from a dense subset of [0,N), scaled by a fixed integer,
suffices for extrapolation in the shift coordinates.
-/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped BigOperators Classical

def Spread (N : ℕ) (τ : ℝ) (p : LawAE) : Prop :=
  ∃ (step : ℤ) (a : Finset ℕ), a ⊆ range N ∧ (τ/64)^2 * N ≤ a.card ∧
    ∀ g : ShiftAE → ℝ, p.avg g = 𝔼 i ∈ a, 𝔼 j ∈ a, g ((i:ℤ)*step,(j:ℤ)*step)

variable {ι : Type} {I : Finset ι}

def law (h : I.Nonempty) (f : ι → ℤ) : LawAE where
  support := I.image f
  μ t := ∑ i ∈ I with f i = t, (1:ℝ) / I.card
  pos _ _ := by positivity
  mass := by
    have hm : ∀ i ∈ I, f i ∈ I.image f := fun _ hi => mem_image_of_mem f hi
    rw [sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ)/I.card),sum_const,nsmul_eq_mul]
    have := card_pos.mpr h
    field_simp

theorem integrate (h : I.Nonempty) (f : ι → ℤ) (g : ℤ → ℝ) :
    ∑ t ∈ (law h f).support, (law h f).μ t * g t = 𝔼 i ∈ I, g (f i) := by
  have hm : ∀ i ∈ I, f i ∈ I.image f := fun _ hi => mem_image_of_mem f hi
  rw [expect_eq_sum_div_card,sum_div,← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro t _
  simp only [law,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]
  ring

theorem sample (h : I.Nonempty) (f : ι → ℤ) (g : ShiftAE → ℝ) :
    (law h f).avg g = 𝔼 i ∈ I, 𝔼 j ∈ I, g (f i,f j) := by
  unfold LawAE.avg
  simp only [mul_assoc,← mul_sum]
  rw [integrate]
  apply expect_congr rfl
  intro i _
  exact integrate _ _ (fun t => g (f i,t))

theorem attach_mean (I : Finset ι) (F : ι → ℝ) :
    (𝔼 i ∈ I, F i) = 𝔼 i : I, F i := by
  rw [expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.card_coe,← sum_attach]
  rfl

theorem samples (h : I.Nonempty) (f : ι → ℤ) :
    Many.Samples (law h f) (fun i : I => f i) := by
  intro g
  rw [sample,attach_mean I]
  apply expect_congr rfl
  intro i _
  exact attach_mean I (fun j => g (f i,f j))

end Niceness.Audit.Progression
