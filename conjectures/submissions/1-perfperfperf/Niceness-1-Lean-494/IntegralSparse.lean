import IntegralRound

/-!
# Sparse columns of a bounded matrix

Partition the input alphabet into equally sized blocks. Rounding to one
column per block keeps its value in the original finite alphabet, apart
from a fixed multiplicative weight equal to the block size.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real

variable {I J G X : Type*} [Fintype I] [Fintype J] [Nonempty J]
  [Fintype G] [Nonempty G] [Fintype X]
variable {Q : Finset ℂ}

open Classical in
def compress (E : I × J ≃ G) (a : I → J × ↥Q) (y : G) : ℂ :=
  if (E.symm y).2 = (a (E.symm y).1).1 then
    (Fintype.card J : ℂ) * (a (E.symm y).1).2.val else 0

omit [Fintype I] [Nonempty J] [Fintype G] [Nonempty G] in
theorem compress_norm (E : I × J ≃ G) (a : I → J × ↥Q)
    (hQ : ∀ q ∈ Q, ‖q‖ ≤ 1) (y : G) : ‖compress E a y‖ ≤ Fintype.card J := by
  unfold compress
  split
  · rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (hQ _ (a _).2.property)
  · simp

omit [Nonempty J] [Nonempty G] in
theorem sum_compress (E : I × J ≃ G) (a : I → J × ↥Q) (M : G → ℂ) :
    ∑ y, M y * compress E a y =
    ∑ i, (Fintype.card J : ℂ) * (M (E (i,(a i).1)) * (a i).2.val) := by
  classical
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [compress, mul_ite, mul_left_comm]

theorem sparse_matrix (E : I × J ≃ G)
    (hQ : ∀ q ∈ Q, ‖q‖ ≤ 1) (f : G → ℂ) (hf : ∀ y, f y ∈ Q)
    {C δ : ℝ} (hδ : 0 < δ) (M : X → G → ℂ)
    (hM : ∀ x y, ‖M x y‖ ≤ C / Fintype.card G)
    (hbig : (2 * Fintype.card J * C)^2 ≤ (Fintype.card G : ℝ) * δ^2) :
    ∃ a : I → J × ↥Q, ∑ x, ‖(∑ y, M x y * f y) - ∑ y, M x y * compress E a y‖ ≤
      Fintype.card X * δ := by
  let v := fun i j x => M x (E (i,j)) * f (E (i,j))
  have hv (i : I) (j : J) (x : X) : ‖v i j x‖ ≤ C / Fintype.card G := by
    unfold v
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hQ _ (hf _))).trans (hM _ _)
  obtain ⟨a,ha⟩ := round_blocks v hv
  let d : I → J × ↥Q := fun i => (a i, ⟨_,hf (E (i,a i))⟩)
  have hcount : (Fintype.card I : ℝ) ≤ Fintype.card G := by
    have hc := Fintype.card_congr E
    rw [Fintype.card_prod] at hc
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := J))).trans_eq hc
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨d, to_mean_error _ hδ ?_⟩
  have he (x : X) :
      (∑ y, M x y * f y) - ∑ y, M x y * compress E d y =
      (∑ i, ∑ j, v i j x) - ∑ i, (Fintype.card J : ℂ) * v i (a i) x := by
    rw [sum_compress, ← Equiv.sum_comp E (fun y => M x y * f y), Fintype.sum_prod_type]
  simp_rw [he]
  apply ha.trans
  calc
    _ ≤ (Fintype.card G : ℝ) * Fintype.card X * (2 * Fintype.card J * (C / Fintype.card G))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity)
    _ = (Fintype.card X : ℝ) * ((2 * Fintype.card J * C)^2 / Fintype.card G) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hG).mpr (by rw [mul_comm (δ^2)]; exact hbig)) (by positivity)

end Niceness.Audit.Circle
