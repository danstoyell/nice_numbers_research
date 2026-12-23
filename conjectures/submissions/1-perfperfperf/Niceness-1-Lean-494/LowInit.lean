import LowStart

/-! # Initial value of the low-list recurrence for the actual inventories -/
noncomputable section
namespace Niceness.Audit.Low
open Finset Completion C3 Exterior
open scoped Classical
variable {b : ℕ}

theorem weight_good {ν : Fin b → ℕ} {F : Finset ℕ}
    (hn : ∀ i : Fin b, i.val ∉ F → ν i = 1) {w : List ℕ} (hw : good F w) :
    weight ν w = 1 := by
  have h : Z ν (counts b w) = 1 := by
    apply prod_eq_one
    intro i _
    by_cases hi : i.val ∈ w
    · simp only [counts, List.count_eq_one_of_mem hw.1 hi, hn i (hw.2 _ hi),
        Nat.descFactorial_one]
    · simp [counts,List.count_eq_zero_of_not_mem hi]
  rw [weight,h, Nat.cast_one]

/-- Explicit initialization. The exceptional labels may include both
omitted and doubled digits, or any further labels already consumed. -/
theorem mean_start {ν : Fin b → ℕ} (hν : D ν ≤ 4) {F : Finset ℕ}
    (hn : ∀ i : Fin b, i.val ∉ F → ν i = 1) {s : ℕ}
    (hs : 6 ≤ s) (he : b = 2^s) (k : ℕ) :
    |mean ν k - 1| ≤ 3 * (startCost k F.card : ℝ) / 2^(s/3) := by
  have hb : 0 < b := by rw [he]; positivity
  let bad := failures (b^k) (fun n => good F (lowWord b k n))
  have heq : mean ν k - 1 =
      (∑ n ∈ range (b^k), (weight ν (lowWord b k n) - 1)) / (b:ℝ)^k := by
    rw [sum_sub_distrib,sub_div,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,
      div_self (by positivity),mean]
  have hh : |∑ n ∈ range (b^k), (weight ν (lowWord b k n) - 1)| ≤ 3 * (bad:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show (bad:ℝ) = ∑ n ∈ range (b^k), if ¬good F (lowWord b k n)
        then (1:ℝ) else 0 by rw [sum_boole]; rfl,mul_sum]
    refine sum_le_sum fun n _ => ?_
    by_cases h : good F (lowWord b k n)
    · simp [h,weight_good hn h]
    · rw [ite_eq_left h,mul_one,abs_le]
      have hw := weight_bounds hν (lowWord b k n)
      constructor <;> linarith
  have hc : (2:ℝ)^(s/3) * bad ≤ (b:ℝ)^k * startCost k F.card := by
    exact_mod_cast low_failures hs he F k
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < (b:ℝ)^k)]
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (b:ℝ)^k)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hc]

theorem mass_one (hb : 0 < b) (n : ℕ) (hn : n ≤ b) :
    mass b b n ≤ 1 ∧ (b:ℝ) * (1 - mass b b n) ≤ (n:ℝ)^2 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    obtain ⟨hu,hl⟩ := ih (by omega)
    have hp := mass_pos (s := b) hb (show n ≤ b by omega)
    have hstep : (b:ℝ) * mass b b (n+1) =
        (b:ℝ) * mass b b n - n * mass b b n := by
      rw [mass_add]
      simp only [mass, Nat.descFactorial_one, pow_one,
        Nat.cast_sub (show n ≤ b by omega)]
      field_simp
    constructor
    · apply (mul_le_mul_iff_right₀ (by positivity : 0 < (b:ℝ))).mp
      rw [hstep]
      exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
    · push_cast
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) n]

def changed (t : Joint.Target b) : Finset ℕ :=
  match t with
  | none => ∅
  | some p => {2*p.val.1,2*p.val.1+1,2*p.val.2,2*p.val.2+1}

theorem changed_card (t : Joint.Target b) : (changed t).card ≤ 4 := by
  cases t with
  | none => simp [changed]
  | some p => exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three 1)

theorem unchanged (t : Joint.Target b) (i : Fin b) (hi : i.val ∉ changed t) :
    Joint.inventory b t i = 1 := by
  cases t with
  | none => rfl
  | some p =>
    simp only [changed,mem_insert,mem_singleton,not_or] at hi
    simp only [Joint.inventory,Joint.qty]
    split_ifs <;> omega

theorem inventory_bound (t : Joint.Target b) : D (Joint.inventory b t) ≤ 4 := by
  have h : (D (Joint.inventory b t):ℝ) ≤ 4 := by
    rw [Joint.multiplicity]
    cases t <;> norm_num [Joint.factor]
  exact_mod_cast h

/-- A fixed one-percent bound at depth T for either inventory. -/
theorem inventory_start {s T : ℕ} (hs : 6 ≤ s) (he : b = 2^s)
    (hT : 1000*(2*T+10)^2 ≤ 2^(s/3)) (t : Joint.Target b) :
    |normalized (Joint.inventory b t) T - 1| ≤ 1/100 := by
  have hb : 0 < b := by rw [he]; positivity
  have heven : Even b := by rw [he]; exact even_two.pow_of_ne_zero (by omega)
  have hq : 2^(s/3) ≤ b := by rw [he]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 2*T ≤ b := by nlinarith
  have hf := changed_card t
  have hc : 1000 * startCost T (changed t).card ≤ 2^(s/3) := by
    apply le_trans _ hT
    apply Nat.mul_le_mul_left
    unfold startCost
    nlinarith [Nat.mul_le_mul_left (2*T+3) hf]
  have hc' : 1000 * (startCost T (changed t).card:ℝ) ≤ 2^(s/3) := by exact_mod_cast hc
  have hm : |mean (Joint.inventory b t) T - 1| ≤ 3/1000 := by
    refine (mean_start (inventory_bound t) (unchanged t) hs he T).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht' : 1000 * ((2*T:ℕ):ℝ)^2 ≤ b := by
    exact_mod_cast (show 1000*(2*T)^2 ≤ b by nlinarith)
  have hmass := mass_one hb _ ht
  have mlo : 999/1000 ≤ mass b b (2*T) := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (b:ℝ))).mp
    linarith
  rw [normalized, size, Joint.inventory_sum heven, div_sub_one (by linarith : mass b b (2*T) ≠ 0),
    abs_div, abs_of_pos (by linarith : 0 < mass b b (2*T)), div_le_iff₀ (by linarith)]
  rw [abs_le] at hm ⊢
  constructor <;> linarith

/-- Uniform estimate at arbitrary legal depth, including duplicates. -/
theorem inventory_low {s T d : ℕ} (hs : 8192 ≤ s) (he : b = 2^s)
    (hT : 1000*(2*T+10)^2 ≤ 2^(s/3)) (hcut : 1152 ≤ T) (ht : T ≤ d)
    (room : 4*d ≤ b) (t : Joint.Target b) :
    |normalized (Joint.inventory b t) d - 1| ≤ 1/(b:ℝ)^2 + 1/100 := by
  have heven : Even b := by rw [he]; exact even_two.pow_of_ne_zero (by omega)
  have hsize : size (Joint.inventory b t) = b := Joint.inventory_sum heven t
  exact (abs_sub_le _ (normalized (Joint.inventory b t) T) _).trans
    (add_le_add (transfer (inventory_bound t) hsize.le hs he hcut ht (by omega))
      (inventory_start (by omega) he hT t))

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.inventory_low
