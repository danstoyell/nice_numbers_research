import ProgressionLaw

/-! # A dense family of dilation parameters with a uniform target label -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped BigOperators Classical

variable {K L : ℕ} {τ : ℝ}

def side (K : ℕ) (τ : ℝ) := ⌊(τ/64)*K⌋₊ + 1

theorem side_pos (K : ℕ) (τ : ℝ) : 0 < side K τ := Nat.succ_pos _

theorem side_lower (K : ℕ) (τ : ℝ) : (τ/64)*K ≤ side K τ := by
  unfold side
  push_cast
  exact (Nat.lt_floor_add_one _).le

theorem side_bound (tp : 0 < τ) {j : ℕ} (h : j ∈ range (side K τ)) :
    (j:ℝ) ≤ τ/64*K :=
  (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp h))).trans (Nat.floor_le (by positivity))

theorem side_lt (tp : 0 < τ) (tu : τ ≤ 1) (kp : 0 < K) {j : ℕ}
    (h : j ∈ range (side K τ)) : j < K := by
  have a := mul_lt_mul_of_pos_right (show τ/64 < 1 by linarith)
    (Nat.cast_pos (α:=ℝ) |>.mpr kp)
  rw [one_mul] at a
  exact Nat.cast_lt.mp ((side_bound tp h).trans_lt a)

def grid (K L : ℕ) (τ : ℝ) := range (side K τ) ×ˢ range (side L τ)
def code (K L : ℕ) (upper : Bool) (u : ℕ × ℕ) :=
  if upper then u.2 + L*u.1 else u.1 + K*u.2

theorem nonempty_side (K : ℕ) (τ : ℝ) : (range (side K τ)).Nonempty :=
  ⟨0,mem_range.mpr (side_pos _ _)⟩

theorem nonempty (K L : ℕ) (τ : ℝ) : (grid K L τ).Nonempty :=
  (nonempty_side K τ).product (nonempty_side L τ)

theorem code_bound (tp : 0 < τ) (kp : 0 < K) (lp : 0 < L)
    {u : ℕ × ℕ} (hu : u ∈ grid K L τ) (upper : Bool) :
    (code K L upper u:ℝ) ≤ τ/32*(K*L) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hu
  have a := side_bound tp h1
  have b := side_bound tp h2
  have c : (1:ℝ) ≤ K := by exact_mod_cast kp
  have d : (1:ℝ) ≤ L := by exact_mod_cast lp
  have a1 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) L)
  have b1 := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) K)
  have a2 := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) u.1) d
  have b2 := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) u.2) c
  unfold code
  split <;> push_cast <;> linarith

variable (tp : 0 < τ) (tu : τ ≤ 1) (kp : 0 < K) (lp : 0 < L)
include tp tu kp lp

theorem code_lt {u : ℕ × ℕ} (hu : u ∈ grid K L τ) (upper : Bool) :
    code K L upper u < K * L := by
  have a := mul_lt_mul_of_pos_right (show τ/32 < 1 by linarith)
    (show (0:ℝ) < K*L by positivity)
  rw [one_mul] at a
  exact_mod_cast (code_bound tp kp lp hu upper).trans_lt a

theorem code_inj (upper : Bool) : Set.InjOn (code K L upper) (grid K L τ) := by
  have aux {x y a b M : ℕ} (hx : x < M) (hy : y < M)
      (he : x+M*a=y+M*b) : x=y ∧ a=b := by
    have eq : x = y := by
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
        using congrArg (fun i => i % M) he
    rw [eq] at he
    exact ⟨eq,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩
  intro x hx y hy he
  obtain ⟨a,b⟩ := mem_product.mp hx
  obtain ⟨c,d⟩ := mem_product.mp hy
  unfold code at he
  split at he
  · obtain ⟨h,k⟩ := aux (side_lt tp tu lp b) (side_lt tp tu lp d) he
    exact Prod.ext k h
  · obtain ⟨h,k⟩ := aux (side_lt tp tu kp a) (side_lt tp tu kp c) he
    exact Prod.ext h k

theorem spread (upper : Bool) (step : ℤ) :
    Spread (K*L) τ (law (nonempty K L τ) (fun u => (code K L upper u:ℤ)*step)) := by
  have hi := code_inj tp tu kp lp upper
  refine ⟨step,(grid K L τ).image (code K L upper),?_,?_,?_⟩
  · intro i h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (code_lt tp tu kp lp hu upper)
  · rw [card_image_of_injOn hi,grid,card_product,card_range,card_range,Nat.cast_mul,Nat.cast_mul]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul (side_lower K τ) (side_lower L τ) (by positivity) (by positivity))
  · intro g
    rw [sample]
    simp only [expect_eq_sum_div_card,card_image_of_injOn hi,sum_image hi]

end Niceness.Audit.Progression
