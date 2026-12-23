import Shift

/-!
# Endpoint error for the auxiliary Cauchy step in Section 7

The interval is represented by `Fin R`. Functions are evaluated on all
integers by their original formulas, so neither negative shifts nor shifts
past the right endpoint require a choice of representatives.
-/

namespace Niceness.Audit.Interval

open Finset
open scoped BigOperators ComplexConjugate

/-- Splitting the same longer sum at `R` and at `k` leaves two endpoint sums
of length `k`. This argument also works when the intervals are disjoint. -/
private theorem sum_shift_nat (g : ℕ → ℂ) (hg : ∀ i, ‖g i‖ ≤ 1) (R k : ℕ) :
    ‖(∑ i ∈ range R, g i) - ∑ i ∈ range R, g (k + i)‖ ≤ 2 * (k : ℝ) := by
  have hb (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) : ‖∑ i ∈ range k, w i‖ ≤ (k : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_card_nsmul (range k) (fun i => ‖w i‖) 1 (fun i _ => hw i)
  have he : (∑ i ∈ range R, g i) - (∑ i ∈ range R, g (k + i)) =
      (∑ i ∈ range k, g i) - ∑ i ∈ range k, g (R + i) := by
    rw [sub_eq_sub_iff_add_eq_add, ← sum_range_add, ← sum_range_add, Nat.add_comm R k]
  rw [he, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb g hg) (hb _ (fun i => hg (R + i))))

private theorem mean_shift_nat (f : ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (R k : ℕ) :
    ‖(𝔼 z : Fin R, f (z.val : ℤ)) - 𝔼 z : Fin R, f ((z.val : ℤ) + k)‖ ≤
      2 * (k : ℝ) / R := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f (i : ℤ)),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => f ((i : ℤ) + k))]
  simpa only [Nat.cast_add, add_comm (k : ℤ)] using
    sum_shift_nat (fun i : ℕ => f (i : ℤ)) (fun i => hf _) R k

/-- The mean of a one-bounded complex function on an interval changes by
at most `2H/R` under any signed integer translation of size at most `H`. -/
theorem translation (f : ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (R H : ℕ)
    (h : ℤ) (hh : |h| ≤ (H : ℤ)) :
    ‖(𝔼 z : Fin R, f (z.val : ℤ)) - 𝔼 z : Fin R, f ((z.val : ℤ) + h)‖ ≤
      2 * (H : ℝ) / R := by
  have hk : h.natAbs ≤ H := by
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  refine LE.le.trans (b := 2 * (h.natAbs : ℝ) / R) ?_
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)) (by positivity))
  rcases le_total 0 h with hp | hn
  · simpa only [Int.natAbs_of_nonneg hp] using mean_shift_nat f hf R h.natAbs
  · have he : (h.natAbs : ℤ) = -h := by omega
    rw [norm_sub_rev]
    simpa only [he, add_assoc, neg_add_cancel, add_zero] using
      mean_shift_nat (fun i => f (i + h)) (fun i => hf _) R h.natAbs

private theorem bounded_mean {X : Type*} [Fintype X] [Nonempty X] (g : X → ℂ)
    (b : ℝ) (hg : ∀ x, ‖g x‖ ≤ b) : ‖𝔼 x, g x‖ ≤ b :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty (fun x _ => hg x))

private theorem mean_pair {X Y : Type*} [Fintype X] [Fintype Y] (g : X × Y → ℂ) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 y, g (x, y) := by
  simpa only [univ_product_univ] using
    expect_product (univ : Finset X) (univ : Finset Y) g

variable {U A : Type*} [Fintype U] [Nonempty U] [Fintype A] [Nonempty A]

/-- The seed-to-shift map need not be injective. -/
theorem mean_translation (f : ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (R H : ℕ)
    (h : U → ℤ) (hh : ∀ u, |h u| ≤ (H : ℤ)) :
    ‖(𝔼 z : Fin R, f (z.val : ℤ)) -
      𝔼 z : Fin R, 𝔼 u, f ((z.val : ℤ) + h u)‖ ≤ 2 * (H : ℝ) / R := by
  have hc (x : ℂ) (g : U → ℂ) : (x - 𝔼 u, g u) = 𝔼 u, (x - g u) := by
    rw [expect_sub_distrib, Fintype.expect_const]
  rw [expect_comm (univ : Finset (Fin R)) (univ : Finset U), hc]
  exact bounded_mean _ _ (fun u => translation f hf R H (h u) (hh u))

/-- The auxiliary average stays inside the norm. After squaring, the
frozen factor disappears and only the two shifted copies of `B` remain.
The endpoint contribution is explicit and uniform in the seed law. -/
theorem cauchy_interval (R H : ℕ) (hR : 0 < R)
    (h : U → ℤ) (hh : ∀ u, |h u| ≤ (H : ℤ))
    (C : A → ℂ) (B : A → ℤ → ℂ) (hC : ∀ a, ‖C a‖ ≤ 1) (hB : ∀ a z, ‖B a z‖ ≤ 1) :
    ‖𝔼 a, C a * 𝔼 z : Fin R, B a (z.val : ℤ)‖ ^ 2 ≤
      (𝔼 u, 𝔼 v, ‖𝔼 a, 𝔼 z : Fin R,
        B a ((z.val : ℤ) + h u) * conj (B a ((z.val : ℤ) + h v))‖) +
        4 * (H : ℝ) / R := by
  let : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp hR
  let f (x : A × Fin R) (u : U) := B x.1 ((x.2.val : ℤ) + h u)
  let c (x : A × Fin R) := C x.1
  let M := 𝔼 a, C a * 𝔼 z : Fin R, B a (z.val : ℤ)
  have hM : ‖M‖ ≤ 1 := by
    apply bounded_mean
    intro a
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hC a)).trans
      (bounded_mean _ _ (fun z => hB a _))
  have herr : ‖M - 𝔼 x, c x * 𝔼 u, f x u‖ ≤ 2 * (H : ℝ) / R := by
    unfold M
    rw [mean_pair, ← expect_sub_distrib]
    apply bounded_mean
    intro a
    dsimp only [f, c]
    rw [← mul_expect, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hC a)).trans
      (mean_translation (B a) (hB a) R H h hh)
  have bound := Shift.cauchy_with_error f c (fun x => hC x.1) M hM _ herr
  rw [show 2 * (2 * (H : ℝ) / R) = 4 * H / R by ring] at bound
  simpa only [M, f, mean_pair] using bound

end Niceness.Audit.Interval
