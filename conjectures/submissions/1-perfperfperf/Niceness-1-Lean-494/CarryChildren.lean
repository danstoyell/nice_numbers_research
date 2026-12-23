import CarryBoxes

/-! # Propagation of a near-maximal row to both chosen outgoing states -/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators

variable {s b m : ℕ}

theorem draws_card (s b : ℕ) : Fintype.card (Draw s b) = b^(s+1) := by
  simp [Draw, pow_succ']

theorem loss_large (s : ℕ) : 1 ≤ loss s := by
  apply one_le_pow₀
  have h : 1 ≤ (width s:ℝ) := by
    exact_mod_cast (show 1 ≤ width s by unfold width; exact Nat.succ_le_of_lt (by positivity))
  linarith

theorem draws_loss (hmb : b ≤ 2 * width s * m) :
    (Fintype.card (Draw s b):ℝ) ≤ (Fintype.card (Draw s m):ℝ) * loss s := by
  rw [draws_card, draws_card, loss, mul_comm]
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmb) _

variable [NeZero b] {f : Fin b → ℂ} {v : State s → ℂ} {c d : State s} {ε : ℝ}

theorem high_next (hf : Contour.Bounded f) (hv : Cap v) (hc : legal c)
    (he : 0 ≤ ε) (h : 1 - ‖op f v c‖ ≤ ε)
    (hm : 0 < m) (hmb : b ≤ 2 * width s * m)
    (e : Draw s m ↪ Draw s b) (hd : ∀ w, next (e w) c = d) :
    1 - ‖v d‖ ≤ loss s * ε := by
  have hcost : 𝔼 w : Draw s b, (1-‖v (next w c)‖) ≤ ε := by
    rw [expect_sub_distrib, Fintype.expect_const]
    linarith [op_le hf v c]
  have hp : 0 < (Fintype.card (Draw s b):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hp] at hcost
  have hp' : 0 < (Fintype.card (Draw s m):ℝ) := by rw [draws_card]; positivity
  apply (mul_le_mul_iff_right₀ hp').mp
  calc
    _ = ∑ w ∈ univ.map e, (1-‖v (next w c)‖) := by
      rw [sum_map]
      simp only [hd, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ w : Draw s b, (1-‖v (next w c)‖) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun w _ _ => sub_nonneg.mpr (hv _ (next_legal (NeZero.pos b) w hc)))
    _ ≤ _ := by
      rw [← mul_assoc]
      rw [mul_comm ε] at hcost
      exact hcost.trans (mul_le_mul_of_nonneg_right (draws_loss hmb) he)

theorem high_children (hf : Contour.Bounded f) (hv : Cap v) (hc : legal c)
    (hs : 0 < s) (hb : width s ≤ b) (he : 0 ≤ ε) (h : 1 - ‖op f v c‖ ≤ ε) :
    1 - ‖v 0‖ ≤ loss s * ε ∧ 1 - ‖v (spike s)‖ ≤ loss s * ε := by
  have hw : 0 < width s := by unfold width; positivity
  let m := b / width s
  have hm : 0 < m := Nat.div_pos hb hw
  have hmb : b ≤ 2*width s*m := by
    have h1 : b < (m+1)*width s := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
    have h2 := Nat.mul_le_mul_right (width s) (by omega : m+1 ≤ 2*m)
    linarith
  obtain ⟨⟨e,he'⟩,⟨e',he''⟩⟩ := boxes hs hm (Nat.mul_div_le b (width s)) hc
  exact ⟨high_next hf hv hc he h hm hmb e he', high_next hf hv hc he h hm hmb e' he''⟩

end Niceness.Audit.Carry
