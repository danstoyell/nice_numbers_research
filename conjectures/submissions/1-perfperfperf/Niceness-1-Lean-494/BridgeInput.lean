import CutTransform
import PermActual

/-! The sparse comparison before reindexing the two words as one list. -/
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit Audit.Joint

def FewMasks (b L : ℕ) (ρ : ℝ) (f : Masks) : Prop :=
  cap b f ∧ ∃ I : Finset ℕ, I ⊆ range L ∧ (I.card : ℝ) ≤ ρ*b ∧
    ∀ i < L, i ∉ I → ∃ β : ℝ, f i = betaAL β

def compareAt (p : Params) (b L₂ L₃ : ℕ) (f g : Masks) (n : ℕ) : ℂ :=
  digitsAJ b L₂ f (n^2) * digitsAJ b L₃ g (n^3) -
  projectedAL (spectrum p b) b (guard p b) (L₂ - 2*guard p b) f (n^2) *
  projectedAL (spectrum p b) b (guard p b) (L₃ - 2*guard p b) g (n^3)

def BridgeInput (p : Params) (ρ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ b ∈ powTwoFamily, N ≤ b →
    ∀ m ∈ A b, ∀ f g : Masks,
      FewMasks b (len b (m^2)) ρ f → FewMasks b (len b (m^3)) ρ g →
      ‖∑ n ∈ Circle.band b (len b (m^2)),
        compareAt p b (len b (m^2)) (len b (m^3)) f g n‖ ≤ exp (-101*b)*(A b).card
end Niceness.SparseWork
