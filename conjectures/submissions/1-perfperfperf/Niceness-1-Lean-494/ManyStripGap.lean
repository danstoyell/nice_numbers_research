import ManyStripValid

/-! # Exact integer divisibility on the high strip, and a size gap on the low strip -/
noncomputable section
namespace Niceness.Audit.StripLayout
open Finset Many
open scoped Classical

variable {L u p j a t s b : ℕ}

theorem Pick.start (w : Pick L u p j a t) (bp : 0<b) :
    b^p*R b u^100 ≤ T b a t := by
  rw [R,T,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right bp (by have := w.lower;omega)

theorem Pick.finish (w : Pick L u p j a t) (bp : 0<b) :
    T b a t*R b u^100 ≤ b^p*(b^L)^(j-1) := by
  rw [R,T,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,mul_comm L]
  exact Nat.pow_le_pow_right bp (by have := w.upper;omega)

theorem Pick.gap (w : Pick L u p j a t) (hb : 1000≤b)
    {A : Finset (Fin b)} (hs : A ⊆ region b s L u p) :
    T b a t*R b u^100 ≤ (b^p)^2 ∨ ∃ d U : ℕ, (b^t)^4 < d ∧ 0 < U ∧
      T b a t = d*U ∧ ∀ i ∈ A, exponent s i = j → b^(place s i)*b ∣ U := by
  have bp : 0 < b := by omega
  rcases w.loc with ⟨_,h⟩|⟨h,_⟩
  · left
    rw [T,R,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right bp (by omega)
  right
  refine ⟨b^(t+a-low L u p j),b^(low L u p j),?_,pow_pos bp _,?_,?_⟩
  · rw [←pow_mul]
    have := w.tu
    have := w.up
    unfold step at h
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · rw [T,←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
  intro i hi eq
  rw [←pow_succ]
  apply pow_dvd_pow
  have hu := (region_mem (hs hi)).2
  rw [eq] at hu
  exact hu

end Niceness.Audit.StripLayout
