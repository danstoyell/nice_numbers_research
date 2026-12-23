import IntegralCharacter

/-!
# Product estimates on the original words at fixed square length
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint

def band (b s : ℕ) := (A b).filter (fun n => len b (n^2) = s)

def bandSum (b s : ℕ) (f : Fin b → Fin b → ℂ) :=
  ∑ n ∈ band b s, Contour.wordProduct f (sample b (word b 2 3 n))

def ActualMany : Prop :=
  ∀ lam rate : ℝ, 0 < lam → 0 < rate →
    ∃ t : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b → ∀ [NeZero b],
      ∀ s : ℕ, ∀ f : Fin b → Fin b → ℂ, (∀ i, Contour.Bounded (f i)) →
      ∀ S : Finset (Fin b), lam*b ≤ S.card → (∀ i ∈ S, Uniform t d (f i)) →
        ‖bandSum b s f‖ ≤ exp (-rate*b) * (A b).card

def ActualFar : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∃ N : ℕ,
    ∀ b ∈ powTwoFamily, N ≤ b → ∀ s : ℕ, ∀ u : Fin b → ℂ,
      Contour.Bounded u → Far u ζ → ∀ f : Fin b → Fin b → ℂ, (∀ i, Contour.Bounded (f i)) →
      ∀ T : Finset (Fin b), (T.card : ℝ) ≤ ρ*b → (∀ i ∉ T, f i = u) →
        ‖bandSum b s f‖ ≤ exp (-c*b) * (A b).card

end Niceness.Audit.Circle
