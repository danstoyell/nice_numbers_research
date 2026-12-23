import BucketTranslate
import BucketFour

noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper
open scoped Classical ComplexConjugate

def moment (R P T W c p : ℕ) (G : ℕ → ℂ) :=
  ∑ y ∈ range W, weight R P c p y *
    ∑ j ∈ range T, ∑ i ∈ range T, ‖four P R G (R^23*c) (p+y) j i‖

def column (R P T W c p : ℕ) (G : ℕ → ℂ) :=
  ∑ y ∈ range W, weight R P c p y * ‖strand P T G (R^23*c) (p+y)‖

variable {R P W m d T : ℕ} {G : ℕ → ℂ}

theorem column_cap {c : ℕ} (h : Cell R P W c) (hg : ∀ x, ‖G x‖ ≤ 1) (p : ℕ) :
    column R P T W c p G ≤ 2*W*(T:ℝ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.mass p) (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (strand_cap hg _ _) (weight_pos _ _ _ _ _)

theorem to_moment (h : Cell R P W (m*d)) (rl : 1000 ≤ R)
    (hd : d ≤ R^25) (p : ℕ)
    (ha : ∀ i ∈ range W, ∃ a : ℤ, |6*(m:ℝ)*((p+i:ℕ):ℝ)/P-a| ≤ 2/(R:ℝ)^100)
    (hg : ∀ x, ‖G x‖ ≤ 1) (T : ℕ) :
    (R:ℝ) * (column R P T W (m*d) p G)^2 ≤
      2*W*(moment R P T W (m*d) p G + 2*W*(T:ℝ)^2) := by
  let w := weight R P (m*d) p
  let u := fun i => strand P T G (R^23*(m*d)) (p+i)
  have hn (i) : 0 ≤ ‖u i‖^2 := sq_nonneg _
  have hb (i) : ‖u i‖^2 ≤ (T:ℝ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (strand_cap hg _ _) 2
  have hw (i) : 0 ≤ w i := weight_pos _ _ _ _ _
  have hcs : (column R P T W (m*d) p G)^2 ≤
      2*W*∑ i ∈ range W, w i * ‖u i‖^2 := by
    have a := sum_mul_sq_le_sq_mul_sq (range W) (fun i => √(w i)) (fun i => √(w i)*‖u i‖)
    simp only [← mul_assoc,Real.mul_self_sqrt (hw _),mul_pow,Real.sq_sqrt (hw _)] at a
    exact a.trans (mul_le_mul_of_nonneg_right (h.mass p)
      (sum_nonneg fun i _ => mul_nonneg (hw i) (hn i)))
  have rp := h.rp
  refine (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b := sum_le_sum (s := range R) fun z hz => shift_weight h rl hd
    (mem_range.mp hz).le p ha (fun i => ‖u i‖^2) hn (sq_nonneg (T:ℝ)) hb
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (R:ℝ) ≠ 0)] at b
  refine b.trans (add_le_add ?_ le_rfl)
  rw [sum_comm]
  unfold moment
  apply sum_le_sum
  intro y _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  simp only [u,← add_assoc p]
  exact four_bound G _ _

end Niceness.Audit.Bucket
