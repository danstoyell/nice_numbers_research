/-
  Soundness of the definitions in `Basic.lean` and `Statements.lean`.

  The root sets are cut out of explicit ranges so that they are finite and
  computable. These lemmas show that the cuts lose nothing: every root meeting
  the defining condition lies inside the range. They also show that every nice
  number passes the digit-sum sieve, so `A_b` really contains all nice roots.
-/
import NicenessConjectures.Statements

namespace Niceness

theorem len_eq_log {b x : ℕ} (hb : 1 < b) (hx : x ≠ 0) : len b x = Nat.log b x + 1 :=
  Nat.length_digits b x hb hx

theorem lt_pow_len {b : ℕ} (hb : 1 < b) (x : ℕ) : x < b ^ len b x :=
  Nat.lt_base_pow_length_digits hb

/-- `ℓ(n^e) ≥ e(ℓ(n) - 1) + 1`. -/
theorem len_pow_ge {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) (e : ℕ) :
    e * (len b n - 1) + 1 ≤ len b (n ^ e) := by
  rw [len_eq_log hb hn, len_eq_log hb (pow_ne_zero e hn), Nat.add_sub_cancel]
  have hpow : b ^ (e * Nat.log b n) ≤ n ^ e := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self b hn) e
  have := Nat.le_log_of_pow_le hb hpow
  omega

/-- The range in `lengthRoots` loses nothing. -/
theorem mem_lengthRoots {b e₁ e₂ n : ℕ} (hb : 1 < b) (he : 0 < e₁ + e₂) :
    n ∈ lengthRoots b e₁ e₂ ↔ len b (n ^ e₁) + len b (n ^ e₂) = b := by
  unfold lengthRoots
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pow_pos (by omega) _
  · have h1 := len_pow_ge hb hn.ne' e₁
    have h2 := len_pow_ge hb hn.ne' e₂
    have hmul : (len b n - 1) * (e₁ + e₂) = e₁ * (len b n - 1) + e₂ * (len b n - 1) := by ring
    have hk : len b n - 1 ≤ (b - 2) / (e₁ + e₂) := (Nat.le_div_iff_mul_le he).2 (by omega)
    have hpos : 0 < len b n := by
      rw [len_eq_log hb hn.ne']; omega
    calc n < b ^ len b n := lt_pow_len hb n
      _ ≤ b ^ rootBound b e₁ e₂ := Nat.pow_le_pow_right (by omega) (by unfold rootBound; omega)

theorem mem_sieveRoots {b e₁ e₂ n : ℕ} (hb : 1 < b) (he : 0 < e₁ + e₂) :
    n ∈ sieveRoots b e₁ e₂ ↔ len b (n ^ e₁) + len b (n ^ e₂) = b ∧ DigitSumOK b e₁ e₂ n := by
  unfold sieveRoots; rw [Finset.mem_filter, mem_lengthRoots hb he]

/-- `L = ⌊(b+3)/5⌋` is the root bound for the square-and-cube problem. -/
theorem rootBound_two_three {b : ℕ} (hb : 2 ≤ b) : rootBound b 2 3 = rootLen b := by
  unfold rootBound rootLen; omega

theorem Pandigital.length_eq {b : ℕ} {w : List ℕ} (h : Pandigital b w) : w.length = b := by
  simpa using List.Perm.length_eq h

theorem list_range_sum (b : ℕ) : (List.range b).sum = ∑ i ∈ Finset.range b, i := by
  induction b with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem Pandigital.sum_eq {b : ℕ} {w : List ℕ} (h : Pandigital b w) :
    w.sum = b * (b - 1) / 2 := by
  rw [List.Perm.sum_eq h, list_range_sum, Finset.sum_range_id]

/-- A number is congruent to its base-`b` digit sum modulo `b - 1`. -/
theorem modEq_digit_sum {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    x ≡ (Nat.digits b x).sum [MOD b - 1] := by
  rcases Nat.lt_or_ge b 3 with h | h
  · have : b - 1 = 1 := by omega
    rw [this]; exact Nat.modEq_one
  · have h1 : b % (b - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega), show b - (b - 1) = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    exact Nat.modEq_digits_sum (b - 1) b h1 x

/-- Every pandigital word for `(e₁, e₂)` comes from a root in the sieve. -/
theorem mem_sieveRoots_of_pandigital {b e₁ e₂ n : ℕ} (hb : 2 ≤ b) (he : 0 < e₁ + e₂)
    (h : Pandigital b (word b e₁ e₂ n)) : n ∈ sieveRoots b e₁ e₂ := by
  rw [mem_sieveRoots (by omega) he]
  refine ⟨?_, ?_⟩
  · have := h.length_eq; simpa [word, len] using this
  · have hs := h.sum_eq
    unfold word at hs; rw [List.sum_append] at hs
    unfold DigitSumOK
    rw [← hs]
    exact Nat.ModEq.add (modEq_digit_sum hb _) (modEq_digit_sum hb _)

/-- Every nice number lies in A_b, hence in I_b. -/
theorem Nice.mem_A {b n : ℕ} (hb : 2 ≤ b) (h : Nice b n) : n ∈ A b :=
  mem_sieveRoots_of_pandigital hb (by norm_num) h

/-- `niceList b` lists exactly the nice numbers of base `b`. -/
theorem mem_niceList {b n : ℕ} (hb : 2 ≤ b) : n ∈ niceList b ↔ Nice b n := by
  unfold niceList
  rw [Finset.mem_sort, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := h.mem_A hb
  unfold A sieveRoots at this
  exact (Finset.mem_filter.1 this).1

/-- The range in `cubeRange` loses nothing: `ℓ(n³) ≤ b` puts `n` inside it. -/
theorem mem_cubeRange {b n : ℕ} (hb : 1 < b) (h : len b (n ^ 3) ≤ b) : n ∈ cubeRange b := by
  unfold cubeRange; rw [Finset.mem_range]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pow_pos (by omega) _
  · have h3 := len_pow_ge hb hn.ne' 3
    calc n < b ^ len b n := lt_pow_len hb n
      _ ≤ b ^ ((b - 1) / 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- P₃ misses no pandigital cube. -/
theorem mem_P3_range {b n : ℕ} (hb : 1 < b) (h : Pandigital b (Nat.digits b (n ^ 3))) :
    n ∈ cubeRange b :=
  mem_cubeRange hb (by have := h.length_eq; unfold len; omega)

/-- N(b) misses no root with `ℓ(n³) = b`. -/
theorem mem_N3_range {b n : ℕ} (hb : 1 < b) (h : len b (n ^ 3) = b) : n ∈ cubeRange b :=
  mem_cubeRange hb h.le

/-- The ranges in `splits` lose nothing. -/
theorem mem_splits {b s c X Y : ℕ} (hb : 1 < b) :
    (X, Y) ∈ splits b s c ↔
      len b X = s ∧ len b Y = c ∧ Pandigital b (Nat.digits b X ++ Nat.digits b Y) := by
  unfold splits
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · rw [← h.1]; exact lt_pow_len hb X
  · rw [← h.2.1]; exact lt_pow_len hb Y

/-- `KNice b 1` is niceness. -/
theorem kNice_one_iff {b n : ℕ} (hb : 1 < b) : KNice b 1 n ↔ Nice b n := by
  unfold KNice Nice Pandigital
  rw [List.perm_iff_count]
  have hlt : ∀ d ∈ word b 2 3 n, d < b := by
    intro d hd
    unfold word at hd
    rcases List.mem_append.1 hd with h | h <;> exact Nat.digits_lt_base hb h
  constructor
  · intro h d
    by_cases hd : d < b
    · rw [h d hd, List.count_eq_one_of_mem (List.nodup_range) (List.mem_range.2 hd)]
    · rw [List.count_eq_zero_of_not_mem (fun hm => hd (hlt d hm)),
          List.count_eq_zero_of_not_mem (fun hm => hd (List.mem_range.1 hm))]
  · intro h d hd
    rw [h d, List.count_eq_one_of_mem (List.nodup_range) (List.mem_range.2 hd)]

end Niceness
