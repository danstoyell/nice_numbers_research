import ManyElim
import Floors
import LargeSieve

/-! # Removing a scalar polynomial phase in four further directions -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint Row
open scoped BigOperators ComplexConjugate

def diff (p : ℤ → ℝ) (u v : ℤ) : ℤ → ℝ := fun z => p (z+u) - p (z+v)

def Vanishes : ℕ → (ℤ → ℝ) → Prop
  | 0,p => ∀ z, p z = 0
  | k+1,p => ∀ u v, Vanishes k (diff p u v)

theorem cubic (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) :
    Vanishes 4 (fun z => p.eval (z:ℝ)) := by
  simp only [Vanishes]
  intro a b c d x y u v z
  have he := cornerDiff_four_polynomial p hp (u-v) (x-y) (c-d) (a-b) (z+v+y+d+b)
  simp only [cornerDiff] at he
  unfold diff
  ring_nf at he ⊢
  exact he

theorem Vanishes.translate {k : ℕ} {p : ℤ → ℝ} (hp : Vanishes k p) (u : ℤ) :
    Vanishes k (fun z => p (z+u)) := by
  induction k generalizing p with
  | zero => exact fun z => hp (z+u)
  | succ k ih =>
    rw [Vanishes] at hp ⊢
    intro x y
    convert ih (hp x y) using 1
    funext z
    simp [diff,add_right_comm]

theorem Vanishes.sub {k : ℕ} {p q : ℤ → ℝ} (hp : Vanishes k p) (hq : Vanishes k q) :
    Vanishes k (p-q) := by
  induction k generalizing p q with
  | zero =>
    rw [Vanishes] at hp hq ⊢
    simp [hp,hq]
  | succ k ih =>
    rw [Vanishes] at hp hq ⊢
    intro u v
    convert ih (hp u v) (hq u v) using 1
    funext z
    simp only [Pi.sub_apply,diff]
    ring

def spin (p : ℤ → ℝ) (F : Unit → ℤ → ℂ) : Unit → ℤ → ℂ :=
  fun a z => wave (p z) * F a z

theorem deriv_spin (p : ℤ → ℝ) (F : Unit → ℤ → ℂ) (u v : ℤ) :
    Row.deriv (spin p F) u v = spin (diff p u v) (Row.deriv F u v) := by
  funext a z
  simp only [Row.deriv,spin,map_mul,Joint.Perm.wave_star,diff,sub_eq_add_neg,wave_add]
  ring

variable {U : Type} [Fintype U] [Nonempty U] {R M k : ℕ} {h : U → ℤ}
    {S : Set ℤ} {F : Unit → ℤ → ℂ} {p : ℤ → ℝ}

theorem phase_zero (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hp : Vanishes k p) (hF : Mask F S) :
    envelope R M h 0 (spin p F) ≤ envelope R M h k F := by
  induction k generalizing p F S with
  | zero =>
    rw [Vanishes] at hp
    have eq : spin p F = F := by funext a z; simp [spin,hp]
    rw [eq]
  | succ k ih =>
    rw [envelope,envelope]
    apply Real.le_sqrt_of_sq_le
    have cap : ∀ a z, ‖spin p F a z‖ ≤ 1 := by
      intro a z
      simpa [spin] using hF.1 a z
    have hstep := Interval.cauchy_interval R M hR h hh (fun _ : Unit => 1) (spin p F)
      (fun _ => norm_one.le) cap
    simp only [one_mul] at hstep
    apply hstep.trans
    apply add_le_add_left
    apply expect_le_expect
    intro u _
    apply expect_le_expect
    intro v _
    rw [Vanishes] at hp
    have hbound := ih (hp (h u) (h v)) (hF.deriv_mask (h u) (h v))
    rw [←deriv_spin] at hbound
    exact hbound

end Niceness.Audit.Many
