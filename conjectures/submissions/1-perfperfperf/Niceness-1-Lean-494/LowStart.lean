import LowTransfer

/-!
# Fixed low depths with a forbidden set

For q a power of two and q³ dividing b, each interval of q roots
contains at most two solutions of a prescribed units square and three
of a prescribed units cube. Successive divided differences suffice,
including for singular residues. For subsequent digits we use the
regular slopes from the low collision argument.
-/
noncomputable section
namespace Niceness.Audit.Low
open Finset Completion C3
open scoped Classical
variable {b q a : ℕ}

private theorem short_diff {t i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j) :
    ¬ (q : ℤ) ∣ ((t+j:ℕ) : ℤ) - ((t+i:ℕ) : ℤ) := by
  intro h
  exact hij (short_mod hi hj (dvd_refl q)
    (Nat.ModEq.add_left_cancel' t (Nat.modEq_iff_dvd.mpr h)))

private theorem split_diff {t i j : ℕ} {z : ℤ} (hq : q = 2^a) (m : ℕ)
    (hi : i < q) (hj : j < q) (hij : i ≠ j)
    (h : (q:ℤ)^(m+1) ∣ (((t+j:ℕ) : ℤ) - ((t+i:ℕ) : ℤ)) * z) :
    (q:ℤ)^m ∣ z := by
  have hn := short_diff (t := t) hi hj hij
  rw [hq,Nat.cast_pow,Nat.cast_ofNat] at h hn ⊢
  rw [← pow_mul, Nat.mul_succ, add_comm] at h
  rw [← pow_mul]
  exact (dyadic_split a (a*m) _ _ h).resolve_left hn

private theorem unit_diff (hd : q^3 ∣ b) {m x y : ℕ} (h : x^m % b = y^m % b) :
    (q:ℤ)^3 ∣ (y:ℤ)^m - (x:ℤ)^m := by
  have hh := dvd_trans (Int.ofNat_dvd.mpr hd)
    (Nat.modEq_iff_dvd.mp (show Nat.ModEq b (x^m) (y^m) from h))
  push_cast at hh
  exact hh

theorem unit_square (hq : q = 2^a) (hd : q^3 ∣ b) (t d : ℕ) :
    ((range q).filter fun i => (t+i)^2 % b = d).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h
  simp only [mem_filter,mem_range] at hi hj hk
  have hs (z : ℕ) (hz : z < q ∧ (t+z)^2 % b = d) (hiz : i ≠ z) :
      (q:ℤ)^2 ∣ ((t+z:ℕ) : ℤ) + ((t+i:ℕ) : ℤ) := by
    apply split_diff (t := t) hq 2 hi.1 hz.1 hiz
    rw [mul_comm,← sq_sub_sq]
    exact unit_diff hd (hi.2.trans hz.2.symm)
  apply short_diff (t := t) hj.1 hk.1 hjk
  have h' := dvd_trans (dvd_pow_self (q:ℤ) (by decide : 2 ≠ 0))
    (dvd_sub (hs k hk hik) (hs j hj hij))
  simpa using h'

theorem unit_cube (hq : q = 2^a) (hd : q^3 ∣ b) (t d : ℕ) :
    ((range q).filter fun i => (t+i)^3 % b = d).card ≤ 3 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,l,hl,hij,hik,hil,hjk,hjl,hkl⟩ := three_lt_card.mp h
  simp only [mem_filter,mem_range] at hi hj hk hl
  let x : ℕ → ℤ := fun z => ((t+z:ℕ) : ℤ)
  have hc (z : ℕ) (hz : z < q ∧ (t+z)^3 % b = d) (hiz : i ≠ z) :
      (q:ℤ)^2 ∣ x z ^ 2 + x i * x z + x i ^ 2 := by
    apply split_diff (t := t) hq 2 hi.1 hz.1 hiz
    change (q:ℤ)^3 ∣ (x z - x i) * _
    rw [show (x z-x i)*(x z^2 + x i*x z + x i^2) = x z^3 - x i^3 by ring]
    exact unit_diff hd (hi.2.trans hz.2.symm)
  have hs (z : ℕ) (hz : z < q ∧ (t+z)^3 % b = d) (hiz : i ≠ z) (hjz : j ≠ z) :
      (q:ℤ)^1 ∣ x z + (x i + x j) := by
    apply split_diff (t := t) hq 1 hj.1 hz.1 hjz
    change (q:ℤ)^2 ∣ (x z - x j) * _
    convert dvd_sub (hc z hz hiz) (hc j hj hij) using 1
    ring
  apply short_diff (t := t) hk.1 hl.1 hkl
  have h' := dvd_sub (hs l hl hil hjl) (hs k hk hik hjk)
  simpa only [pow_one, add_sub_add_right_eq_sub] using h'

private theorem unit_hits (hq : q = 2^a) (hd : q^3 ∣ b) (t : ℕ) (F : Finset ℕ) :
    ((range q).filter fun i => (t+i)^2 % b ∈ F).card ≤ F.card * 2 ∧
    ((range q).filter fun i => (t+i)^3 % b ∈ F).card ≤ F.card * 3 := by
  constructor
  · rw [← sum_card_fiberwise_eq_card_filter (range q) F (fun i => (t+i)^2 % b)]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := F) (fun d _ => unit_square hq hd t d))
  · rw [← sum_card_fiberwise_eq_card_filter (range q) F (fun i => (t+i)^3 % b)]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := F) (fun d _ => unit_cube hq hd t d))

def good (F : Finset ℕ) (w : List ℕ) := w.Nodup ∧ ∀ d ∈ w, d ∉ F

def clean (b q : ℕ) (F : Finset ℕ) (k x : ℕ) :=
  regular q x ∧ good F (bottom b x k)

theorem first_clean (hq : q = 2^a) (hd : q^3 ∣ b) (F : Finset ℕ) :
    q * failures b (clean b q F 1) ≤ b * (3 + 5 * F.card) := by
  apply block_bound (dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) hd)
  intro t
  obtain ⟨hs,hc⟩ := unit_hits hq hd t F
  have h := count_three (range q) (fun i => ¬ regular q (t+i))
    (fun i => (t+i)^2 % b ∈ F) (fun i => (t+i)^3 % b ∈ F) (regular_cost hq t) hs hc
  rw [show 3 + 5*F.card = 3 + F.card*2 + F.card*3 by omega]
  apply le_trans _ h
  apply card_le_card
  intro i hi
  obtain ⟨hi,hbad⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra! hh
  exact hbad ⟨hh.1, by
    simp [good,bottom,dig,units_separate hq hd hh.1,hh.2.1,hh.2.2]⟩

theorem prefix_clean (hq : q = 2^a) (h4 : 4 ≤ q) (hd : q^3 ∣ b) (hb : 0 < b)
    (F : Finset ℕ) {k x : ℕ} (hk : 0 < k) (hx : clean b q F k x) :
    q * failures b (fun z => clean b q F (k+1) (x+b^k*z)) ≤ b*(4*k+1+2*F.card) := by
  have hqb := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) hd
  have hp := dvd_pow_self b hk.ne'
  apply block_bound hqb
  intro t
  let D := (bottom b x k).toFinset ∪ F
  have hc : D.card ≤ 2*k + F.card := by
    apply (card_union_le _ _).trans
    rw [List.toFinset_card_of_nodup hx.2.1,bottom_length]
  have h := step_cost hq h4 hd hx.1 (x^2/b^k) (x^3/b^k) t D
  refine le_trans ?_ (h.trans (by omega))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hbad⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra! hh
  apply hbad
  refine ⟨regular_lift hx.1 (dvd_trans hqb hp) _,?_⟩
  rw [bottom,bottom_shift hb]
  unfold dig
  rw [square_lift (by positivity) hp,cube_lift (by positivity) hp]
  simp only [D, mem_union, List.mem_toFinset,not_or] at hh
  simp [good,hh.1.1,hh.1.2,hh.2.1.1,hh.2.1.2,hh.2.2,hx.2.1]
  exact hx.2.2

theorem clean_step (hq : q = 2^a) (h4 : 4 ≤ q) (hd : q^3 ∣ b) (hb : 0 < b)
    (F : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    q * failures (b^(k+1)) (clean b q F (k+1)) ≤
      b * (q * failures (b^k) (clean b q F k)) + b^(k+1)*(4*k+1+2*F.card) := by
  rw [pow_succ, failures_columns, mul_sum, failures_sum (b^k), mul_sum, mul_sum, mul_assoc (b^k)]
  have hu : b^k*(b*(4*k+1+2*F.card)) =
      ∑ _x ∈ range (b^k), b*(4*k+1+2*F.card) := by simp
  rw [hu, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : clean b q F k x
  · rw [ite_eq_right (not_not.mpr h),mul_zero,mul_zero,zero_add]
    exact prefix_clean hq h4 hd hb F hk h
  · rw [ite_eq_left h,mul_one,mul_comm b q]
    apply Nat.le_add_right_of_le
    apply Nat.mul_le_mul_left
    exact (card_filter_le _ _).trans (le_of_eq (card_range b))

def startCost (k m : ℕ) := 2*k^2 + k + (2*k+3)*m

theorem clean_bound (hq : q = 2^a) (h4 : 4 ≤ q) (hd : q^3 ∣ b) (hb : 0 < b)
    (F : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    q * failures (b^k) (clean b q F k) ≤ b^k * startCost k F.card := by
  induction k, hk using Nat.le_induction with
  | base => simpa [startCost] using first_clean hq hd F
  | succ k hk ih =>
    refine (clean_step hq h4 hd hb F hk).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left b ih) _).trans ?_)
    rw [pow_succ b k,← mul_assoc b, mul_comm b (b^k), ← mul_add]
    apply Nat.mul_le_mul_left
    unfold startCost
    nlinarith

/-- Simultaneous collision and forbidden-label estimate for any low depth. -/
theorem low_failures {s : ℕ} (hs : 6 ≤ s) (he : b = 2^s) (F : Finset ℕ) (k : ℕ) :
    2^(s/3) * failures (b^k) (fun n => good F (lowWord b k n)) ≤
      b^k * startCost k F.card := by
  by_cases hk : k = 0
  · simp [hk,failures,good,lowWord,paired,lowDigits]
  have h4 : 4 ≤ 2^(s/3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s/3)
  have hd : (2^(s/3))^3 ∣ b := by rw [he,← pow_mul]; exact Nat.pow_dvd_pow _ (by omega)
  refine le_trans ?_ (clean_bound rfl h4 hd (by rw [he]; positivity) F k (by omega))
  apply Nat.mul_le_mul_left
  apply failures_mono
  intro n hn
  have h : (bottom b n k).Perm (lowWord b k n) := bottom_perm _ _ _
  exact ⟨h.nodup_iff.mp hn.2.1,fun d hd' => hn.2.2 d (h.mem_iff.mpr hd')⟩

end Niceness.Audit.Low
