import MiddleWord
import MiddleRate

/-! From the middle cube window to the sum on a legal band. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {b s e c M : ℕ} [NeZero b] {F : Circle.Masks b}
variable {q x : ℝ} {P : (Fin b → ℂ) → Prop}

def selected_positions (b s : ℕ) (F : Circle.Masks b) (P : (Fin b → ℂ) → Prop)
    (C : Finset ℕ) : Prop :=
  ∀ i ∈ C, ∃ hi : s+(rootLen b+i) < b, P (F ⟨_,hi⟩)

theorem band (hM : Money order M) (hb : M ≤ b)
    (hc : 0 < c) (he : 0 < e) (hd : 100*divisor c e ≤ b)
    (h0 : c*(4*e+4*parts) ≤ rootLen b)
    (hfam : b ∈ powTwoFamily) (hq : 0 < q) (hqu : q ≤ 1)
    (hr : Ready order q P) (hsmall : (q^e)^40*M ≤ 1)
    (hx : 0 < x) (hm : 20*divisor c e*x ≤ log M) (hl : 3*log b ≤ x*b)
    (hf : ∀ i, Contour.Bounded (F i)) (C : Finset ℕ) (hC : coreAI (rootLen b) C)
    (hden : rootLen b ≤ c*C.card) (hh : selected_positions b s F P C) :
    ‖Circle.bandSum b s F‖ ≤ exp (-x*b)*(A b).card := by
  have big := hM.1
  have hi : divisor c e ≤ rootLen b := by unfold rootLen; omega
  have dy : ∃ u, b=2^u := by obtain ⟨u,_,_,hu⟩ := hfam; exact ⟨u,hu⟩
  have a := normalize hfam (by omega) (divisor_pos c e) hd (by omega : 0 < M) hx hm hl
  rw [Circle.bandSum, Circle.band, sum_filter]
  refine le_trans ?_ a
  apply Weyl.sieve_bound (by omega)
  intro α
  rw [actual (by omega) hf]
  refine canonical hM hb hc he hi h0 dy hq hqu hr hsmall _ _ C hC hden ?_ _ ?_ α
  · intro i h
    obtain ⟨h₁,h₂⟩ := hh i h
    rw [restrict_weights hf h₁]
    exact h₂
  · intro i j
    simp only [band_test]
    split <;> simp

end Niceness.Audit.Core
