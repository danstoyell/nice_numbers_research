import CarryFar

/-! Uniform choice of the digit contraction over all active orders. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real Carry

variable {b s m : ℕ} [NeZero b]

def Ready (t : ℕ) (q : ℝ) (P : (Fin b → ℂ) → Prop) : Prop :=
  ∀ s ∈ Icc 2 t, ∀ (m : ℕ) (f : Masks b), (∀ i, Contour.Bounded (f i)) →
    ∀ S : Finset ℕ, S ⊆ range m → (∀ i ∈ S, P (f i)) →
    Dual.gowersNorm s (packet m f) ≤ q^(S.card-2)

theorem common_far (t : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N : ℕ, ∀ b ≥ N, ∀ [NeZero b],
      Ready t q (b := b) (fun f => Circle.Far f ζ) := by
  induction t with
  | zero =>
    refine ⟨1/2,by norm_num,by norm_num,1,?_⟩
    intro b hb inst s hs
    simp at hs
  | succ t ih =>
    obtain ⟨p,hp,hpu,N,hN⟩ := ih
    by_cases ht : 2 ≤ t+1
    · obtain ⟨q,hq,hqu,M,hM⟩ := word_far (t+1) ht hζ
      refine ⟨max p q,lt_max_of_lt_left hp,max_lt hpu hqu,N+M,?_⟩
      intro b hb inst s hs m f hf S hS h
      obtain ⟨h1,h2⟩ := mem_Icc.mp hs
      rcases eq_or_lt_of_le h2 with rfl|h'
      · exact (hM b (by omega) m f hf S hS h).trans
          (pow_le_pow_left₀ hq.le (le_max_right _ _) _)
      · exact (hN b (by omega) _ (mem_Icc.mpr ⟨h1,by omega⟩) m f hf S hS h).trans
          (pow_le_pow_left₀ hp.le (le_max_left _ _) _)
    · refine ⟨p,hp,hpu,N,?_⟩
      intro b hb inst s hs
      obtain ⟨h1,h2⟩ := mem_Icc.mp hs
      omega

def restrict (f : ℕ → ℕ → ℂ) (i : ℕ) (a : Fin b) := f i a.val

def zword (b m : ℕ) [NeZero (b^m)] (f : ℕ → ℕ → ℂ) (x : ZMod (b^m)) :=
  ∏ i ∈ range m, f i (x.val / b^i % b)

theorem change_model (n : ℕ) [NeZero n] (f : ℕ → ℂ) :
    Dual.cubePower s (fun x : ZMod n => f x.val) =
    Dual.cubePower s (fun x : Fin n => f x.val) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

end Niceness.Audit.Core
