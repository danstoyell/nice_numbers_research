import ManyHeight

/-! # A single power under the full-interval Weyl estimate -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint JointHeight

variable {I : Type} [Fintype I] {b N j m H r : ℕ} {X : ℝ}

theorem power_weyl (hb : 400000000 ≤ b) (hN : 0 < N) (hx : Real.exp b ≤ X)
    (hu : X ≤ (N:ℝ)^3) (hj : j = 2 ∨ j = 3)
    {k : ℤ} (hh : ¬ HeightBelow (N^j:ℕ) k X) :
    ‖∑ n ∈ range N, wave ((k:ℝ)*(n:ℝ)^j/((N^j:ℕ):ℝ))‖ ≤ (N:ℝ)/X^(1/1000:ℝ) := by
  have apply_both (a c : ℤ)
      (h : ¬ HeightBelow (N^2:ℕ) a X ∨ ¬ HeightBelow (N^3:ℕ) c X) :=
    Weyl.polynomial_average (N := N) (U := fun _ => 1) (Z := fun _ => 1)
      hb (by decide : 0 < 1) (by positivity) (by positivity) (by simpa)
      (by simp) (by simp) hx hu h (by simp) (by simp) (by simp) 0
  rcases hj with rfl|rfl
  · simpa [phase,C3.turnZ,wave] using apply_both k 0 (.inl hh)
  · simpa [phase,C3.turnZ,wave] using apply_both 0 k (.inr hh)

def mode (b m j : ℕ) (a : I → ℕ) (u : I → Fin H) (n : ℕ) :=
  wave ((pack b a u:ℝ)*(n:ℝ)^j/((b^m:ℕ):ℝ))

theorem off_mode {a : I → ℕ} (ha : Function.Injective a)
    (lo : ∀ i, r ≤ a i) (hi : ∀ i, a i + r ≤ m)
    (hb : 400000000 ≤ b) (hh : H ≤ b)
    (hN : 0 < N) (hj : j = 2 ∨ j = 3) (hm : b^m = N^j)
    (hX : Real.exp b ≤ X) (hu : X ≤ (N:ℝ)^3)
    (hx : X ≤ ((b^r:ℕ):ℝ)) (hx' : 2*X*(Fintype.card I * (H:ℝ)) ≤ ((b^r:ℕ):ℝ))
    (hA : 2*X ≤ ((b^m:ℕ):ℝ)) {u v : I → Fin H} (hne : u ≠ v) :
    ‖∑ n ∈ range N, mode b m j a u n * star (mode b m j a v n)‖ ≤ (N:ℝ)/X^(1/1000:ℝ) := by
  have hc := high_pack ha lo hi (by omega : 0 < b) hh hne hx hx' hA
  rw [hm] at hc
  have h := power_weyl hb hN hX hu hj hc
  rw [←hm] at h
  apply le_trans _ h
  apply le_of_eq
  apply congrArg norm
  apply sum_congr rfl
  intro n _
  rw [mode,mode,Complex.star_def,Joint.Perm.wave_star,←wave_add,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast,sub_mul,sub_div,sub_eq_add_neg]

end Niceness.Audit.Many
