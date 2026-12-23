import UpperAverage

/-!
# Expressing the stage fees through unshifted boundary counts

The discrepancy and slope failures have separate accounts. This bound
keeps only the original unshifted cuts in every nuisance window.
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid

def cuts (R : ℕ) (τ : ℝ) (l : List WindowAD) :=
  (l.map fun w => ((cutsAD w τ R 0).card:ℝ)).sum

def ends (s H n : ℕ) : ℝ := s*((H:ℝ)+2*(n+(s:ℝ)*H))

theorem ends_step (s H n : ℕ) :
    (H:ℝ)+2*n + ends s H (n+H) ≤ ends (s+1) H n := by
  unfold ends
  push_cast
  linarith [show 0 ≤ (s:ℝ)*H by positivity, Nat.cast_nonneg (α := ℝ) H]

theorem debit_le (R H : ℕ) (τ : ℝ) (l : List WindowAD) (n : ℕ) :
    debit R H τ l n ≤ (2:ℝ)^l.length *
      (4*(ends l.length H n + cuts R τ l)/R) := by
  induction l generalizing n with
  | nil => simp [debit,ends,cuts]
  | cons w l ih =>
    rw [debit,List.length_cons,pow_succ']
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (n+H)) (by norm_num))).trans
    have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 2*x := by intros; linarith
    apply (add_le_add (h2 _ (by positivity)) le_rfl).trans
    rw [← mul_add,← mul_add,mul_assoc,←add_div,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [cuts,List.map_cons,List.sum_cons]
    linarith [ends_step l.length H n]

theorem error_le {M K R H T S s : ℕ} [NeZero M] {τ E : ℝ}
    {u : Family} (h : Admissible M K R S H T s τ E u) :
    errorCost R H T τ u ≤
      (2:ℝ)^s * (4*(T*ends s H 0 + ∑ i ∈ range T, cuts R τ (u.windows i))/R) +
        u.bad.card := by
  apply add_le_add _ le_rfl
  have hc (i : ℕ) (_hi : i ∈ range T) :=
    (debit_le R H τ (u.windows i) 0)
  have hb := sum_le_sum (s := range T) fun i hi => show
      debit R H τ (u.windows i) 0 ≤ (2:ℝ)^s * (4*(ends s H 0 + cuts R τ (u.windows i))/R) by
    simpa only [h.length i (mem_range.mp hi)] using hc i hi
  apply hb.trans_eq
  rw [← mul_sum, ← sum_div, ← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

end Niceness.Audit.Upper
