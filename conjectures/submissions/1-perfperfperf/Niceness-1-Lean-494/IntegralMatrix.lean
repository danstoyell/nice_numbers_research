import IntegralSparse
import Dual

/-!
# Each nonempty cube vertex is a uniform coordinate

Fixing the other factors, the dual cube average is a matrix in this
coordinate. Every entry has size at most the product of the other
bounds divided by the group order.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] {j : ℕ}

abbrev Vertex (j : ℕ) := Finset (Fin j)

def loc (x : G) (ω : Vertex j) (h : Fin j → G) := x + ∑ i ∈ ω, h i

def cube (s : Finset (Vertex j)) (a : Vertex j → G → ℂ) (x : G) : ℂ :=
  𝔼 h : Fin j → G, ∏ ω ∈ s, a ω (loc x ω h)

theorem loc_uniform (x : G) {ω : Vertex j} (hω : ω.Nonempty) (f : G → ℝ) :
    𝔼 h, f (loc x ω h) = 𝔼 y, f y := by
  obtain ⟨i,hi⟩ := hω
  have shift (h : Fin j → G) (t : G) : loc x ω (h + Pi.single i t) = loc x ω h + t := by
    simp [loc, Pi.single_apply, sum_add_distrib, hi, add_assoc]
  calc
    _ = 𝔼 t : G, 𝔼 h, f (loc x ω h + t) := by
      rw [← Fintype.expect_const (ι := G) (𝔼 h, f (loc x ω h))]
      apply expect_congr rfl
      intro t _
      symm
      apply Fintype.expect_equiv (Equiv.addRight (Pi.single i t))
      intro h
      exact congrArg f (shift h t).symm
    _ = _ := by
      rw [expect_comm]
      have he (h : Fin j → G) : 𝔼 t : G, f (loc x ω h + t) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (loc x ω h)) _ _ (fun _ => rfl)
      simp_rw [he]
      exact Fintype.expect_const _

theorem norm_average {X : Type} [Fintype X] (f : X → ℂ) :
    ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

open Classical in
def entry (s : Finset (Vertex j)) (a : Vertex j → G → ℂ) (ω : Vertex j) (x y : G) : ℂ :=
  𝔼 h, if loc x ω h = y then ∏ γ ∈ s.erase ω, a γ (loc x γ h) else 0

theorem entry_bound {s : Finset (Vertex j)} {a : Vertex j → G → ℂ}
    {D : ℝ} (hD : 1 ≤ D) (ha : ∀ γ ∈ s, ∀ y, ‖a γ y‖ ≤ D)
    {ω : Vertex j} (hω : ω.Nonempty) (x y : G) :
    ‖entry s a ω x y‖ ≤ D ^ s.card / Fintype.card G := by
  classical
  unfold entry
  refine (norm_average _).trans ?_
  calc
    _ ≤ 𝔼 h, (if loc x ω h = y then D^s.card else 0) := by
      apply expect_le_expect
      intro h _
      split_ifs
      · rw [norm_prod]
        calc
          _ ≤ ∏ _γ ∈ s.erase ω, D := prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun γ hγ => ha _ (mem_of_mem_erase hγ) _)
          _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hD card_erase_le
      · simp
    _ = _ := by
      rw [loc_uniform x hω (fun t => if t = y then D^s.card else 0),
        Fintype.expect_eq_sum_div_card]
      simp

theorem cube_col {s : Finset (Vertex j)} (a : Vertex j → G → ℂ)
    {ω : Vertex j} (hω : ω ∈ s) (f : G → ℂ) (x : G) :
    cube s (Function.update a ω f) x = ∑ y, entry s a ω x y * f y := by
  classical
  unfold cube entry
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro h _
  rw [← mul_prod_erase s _ hω]
  simp only [Function.update_self, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun γ hγ => by rw [Function.update_of_ne (mem_erase.mp hγ).1]

end Niceness.Audit.Circle
