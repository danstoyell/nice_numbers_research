import NicenessConjectures.Lemmas

/-!
# Every large base of the family has a root passing the sieve

For `b = 2^k` with `k ≥ 7` and `4 ∤ k`, the set `A_b` (roots with
`ℓ(n²) + ℓ(n³) = b` and `n² + n³ ≡ b(b-1)/2 (mod b-1)`) is nonempty.

The witness is the least multiple of `b - 1` that is at least `c·b^m`, where
`b = 5m + r`. The leading part `c` is a power of two chosen so that `c²` and `c³`
fall on the correct sides of `b` and `b²`:
- `b ≡ 2 (mod 5)`: `c = 1`;
- `b ≡ 3 (mod 5)`: `c = 2^⌈k/3⌉`;
- `b ≡ 4 (mod 5)`: `c = 2^(k/2)`.
Powers of two are never `≡ 0`, and the family excludes `≡ 1`.
-/
namespace Niceness.Audit.SievePos
open Finset

theorem len_of_bounds {b x e : ℕ} (hb : 1 < b) (h1 : b ^ e ≤ x) (h2 : x < b ^ (e + 1)) :
    len b x = e + 1 := by
  have hx : x ≠ 0 := by have := pow_pos (show 0 < b by omega) e; omega
  rw [len_eq_log hb hx, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- Multiples of `b - 1` pass the digit-sum test when `b` is even. -/
theorem digitSum_of_dvd {b n : ℕ} (he : Even b) (hd : b - 1 ∣ n) : DigitSumOK b 2 3 n := by
  unfold DigitSumOK
  have hz : n ^ 2 + n ^ 3 ≡ 0 [MOD b - 1] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_add (dvd_pow hd (by decide)) (dvd_pow hd (by decide)))
  apply hz.trans
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  obtain ⟨h, rfl⟩ := he
  have H : (h + h) * (h + h - 1) / 2 = h * (h + h - 1) := by
    rw [show h + h = 2 * h by ring, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [H]
  exact dvd_mul_left _ _

/-- A multiple of `b - 1` in `[c·b^m, (c+1)·b^m)`. -/
theorem window {b m c : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ∃ n, b - 1 ∣ n ∧ c * b ^ m ≤ n ∧ n < (c + 1) * b ^ m := by
  set X := c * b ^ m
  have hq : 0 < b - 1 := by omega
  refine ⟨(X + (b - 2)) / (b - 1) * (b - 1), dvd_mul_left _ _, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := X + (b - 2)) hq
    omega
  · have h1 := Nat.div_mul_le_self (X + (b - 2)) (b - 1)
    have h2 : b ≤ b ^ m := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm
    have : (c + 1) * b ^ m = X + b ^ m := by ring
    omega

/-- The lengths of `n²` and `n³` for `n ∈ [c·b^m, (c+1)·b^m)`. -/
theorem lengths {b m c n i j : ℕ} (hb : 1 < b)
    (lo : c * b ^ m ≤ n) (hi : n < (c + 1) * b ^ m)
    (s1 : b ^ i ≤ c ^ 2) (s2 : (c + 1) ^ 2 ≤ b ^ (i + 1))
    (t1 : b ^ j ≤ c ^ 3) (t2 : (c + 1) ^ 3 ≤ b ^ (j + 1)) :
    len b (n ^ 2) + len b (n ^ 3) = 5 * m + i + j + 2 := by
  have bp : 0 < b ^ m := pow_pos (by omega) m
  have a2 : b ^ (2 * m + i) ≤ n ^ 2 := by
    calc b ^ (2 * m + i) = b ^ i * (b ^ m) ^ 2 := by ring
      _ ≤ c ^ 2 * (b ^ m) ^ 2 := Nat.mul_le_mul_right _ s1
      _ = (c * b ^ m) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left lo 2
  have b2 : n ^ 2 < b ^ (2 * m + i + 1) := by
    calc n ^ 2 < ((c + 1) * b ^ m) ^ 2 := Nat.pow_lt_pow_left hi (by decide)
      _ = (c + 1) ^ 2 * (b ^ m) ^ 2 := by ring
      _ ≤ b ^ (i + 1) * (b ^ m) ^ 2 := Nat.mul_le_mul_right _ s2
      _ = b ^ (2 * m + i + 1) := by ring
  have a3 : b ^ (3 * m + j) ≤ n ^ 3 := by
    calc b ^ (3 * m + j) = b ^ j * (b ^ m) ^ 3 := by ring
      _ ≤ c ^ 3 * (b ^ m) ^ 3 := Nat.mul_le_mul_right _ t1
      _ = (c * b ^ m) ^ 3 := by ring
      _ ≤ n ^ 3 := Nat.pow_le_pow_left lo 3
  have b3 : n ^ 3 < b ^ (3 * m + j + 1) := by
    calc n ^ 3 < ((c + 1) * b ^ m) ^ 3 := Nat.pow_lt_pow_left hi (by decide)
      _ = (c + 1) ^ 3 * (b ^ m) ^ 3 := by ring
      _ ≤ b ^ (j + 1) * (b ^ m) ^ 3 := Nat.mul_le_mul_right _ t2
      _ = b ^ (3 * m + j + 1) := by ring
  rw [len_of_bounds hb a2 b2, len_of_bounds hb a3 b3]
  ring

/-- `A_b` is nonempty once the leading part `c` is placed correctly. -/
theorem A_pos_of {b m c i j : ℕ} (hb : 2 ≤ b) (he : Even b) (hm : 1 ≤ m)
    (hsum : b = 5 * m + i + j + 2)
    (s1 : b ^ i ≤ c ^ 2) (s2 : (c + 1) ^ 2 ≤ b ^ (i + 1))
    (t1 : b ^ j ≤ c ^ 3) (t2 : (c + 1) ^ 3 ≤ b ^ (j + 1)) :
    0 < (A b).card := by
  obtain ⟨n, hd, lo, hi⟩ := window (c := c) hb hm
  apply Finset.card_pos.mpr
  refine ⟨n, ?_⟩
  rw [mem_sieveRoots (by omega) (by decide)]
  exact ⟨by rw [lengths (by omega) lo hi s1 s2 t1 t2]; omega, digitSum_of_dvd he hd⟩

theorem A_pos {b : ℕ} (hf : b ∈ powTwoFamily) (hb : 2 ^ 7 ≤ b) : 0 < (A b).card := by
  obtain ⟨k, hk3, hk4, rfl⟩ := hf
  have hk : 7 ≤ k := by
    by_contra h
    have : 2 ^ k < 2 ^ 7 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have he : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  -- 2^k mod 5 is determined by k mod 4.
  have hmod : 2 ^ k % 5 = 2 ^ (k % 4) % 5 := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with hr | hr | hr
  · -- b ≡ 2 (mod 5): c = 1, both lengths minimal.
    rw [hr] at hmod
    norm_num at hmod
    apply A_pos_of (m := (2 ^ k - 2) / 5) (c := 1) (i := 0) (j := 0) h2 he
      (by omega) (by omega) (by simp) (by simp; omega) (by simp)
      (by simp; omega)
  · -- b ≡ 4 (mod 5): c = 2^(k/2), so c² = b.
    rw [hr] at hmod
    norm_num at hmod
    set c := 2 ^ (k / 2) with hc
    have hcc : c ^ 2 = 2 ^ k := by
      rw [hc, ← pow_mul]; congr 1; omega
    have c8 : 8 ≤ c := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ c := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (c + 1) ^ 3 ≤ (c ^ 2) ^ (1 + 1) := by
      calc (c + 1) ^ 3 ≤ (2 * c) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * c ^ 3 := by ring
        _ ≤ c * c ^ 3 := Nat.mul_le_mul_right _ c8
        _ = (c ^ 2) ^ (1 + 1) := by ring
    have h1 : (c + 1) ^ 2 ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    apply A_pos_of (m := (2 ^ k - 4) / 5) (c := c) (i := 1) (j := 1) h2 he
      (by omega) (by omega)
    · rw [pow_one, hcc]
    · rw [← hcc]; exact h1.trans h3
    · rw [pow_one, ← hcc]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    · rw [← hcc]; exact h3
  · -- b ≡ 3 (mod 5): c = 2^⌈k/3⌉, so b ≤ c³ and 2c² ≤ b.
    rw [hr] at hmod
    norm_num at hmod
    set c := 2 ^ ((k + 2) / 3) with hc
    have hc3 : 2 ^ k ≤ c ^ 3 := by
      rw [hc, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hc2 : 2 * c ^ 2 ≤ 2 ^ k := by
      rw [hc, ← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    have c4 : 4 ≤ c := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ c := Nat.pow_le_pow_right (by decide) (by omega)
    have hs2 : (c + 1) ^ 2 ≤ 2 ^ k := by nlinarith
    apply A_pos_of (m := (2 ^ k - 3) / 5) (c := c) (i := 0) (j := 1) h2 he
      (by omega) (by omega)
    · simp; nlinarith
    · simpa using hs2
    · simpa using hc3
    · have : c + 1 ≤ 2 ^ k := by nlinarith
      calc (c + 1) ^ 3 = (c + 1) ^ 2 * (c + 1) := by ring
        _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hs2 this
        _ = (2 ^ k) ^ (1 + 1) := by ring

end Niceness.Audit.SievePos

#print axioms Niceness.Audit.SievePos.A_pos
