import NicenessConjectures.Lemmas

/- A lower bound for the sieve on an explicit subsequence.
   No distributional information about the power digits is used. -/
namespace Niceness.Audit
open Finset Real

private theorem band_length {b n l s : ℕ}
    (hs : 9 ≤ s) (hb : b = s^2) (hl : b = 5*l + 9)
    (lo : s * b^(l+1) ≤ n) (hi : n < 2*s * b^(l+1)) :
    len b (n^2) + len b (n^3) = b := by
  have hb' : 1 < b := by omega
  have hp : 0 < n := lt_of_lt_of_le (by positivity) lo
  have he : 8*s^3 < b^2 := by
    rw [hb, ← pow_mul]
    calc
      _ < s * s^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  have h : b^(2*l+3) = (s*b^(l+1))^2 := by
    rw [mul_pow, ← hb, ← pow_mul, ← pow_succ']; congr 1; omega
  have a : b^(2*l+3) ≤ n^2 := h.le.trans (Nat.pow_le_pow_left lo _)
  have c : n^2 < b^(2*l+3+1) := by
    calc
      _ < (2*s*b^(l+1))^2 := Nat.pow_lt_pow_left hi (by decide)
      _ = 4 * (s*b^(l+1))^2 := by ring
      _ < b * (s*b^(l+1))^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by rw [← h, pow_succ' _ (2*l+3)]
  have d : b^(3*l+4) ≤ n^3 := by
    calc
      _ = b * (b^(l+1))^3 := by rw [← pow_mul, ← pow_succ']; congr 1; omega
      _ ≤ s^3 * (b^(l+1))^3 := by
        apply Nat.mul_le_mul_right
        rw [hb]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      _ = (s*b^(l+1))^3 := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have e : n^3 < b^(3*l+4+1) := by
    calc
      _ < (2*s*b^(l+1))^3 := Nat.pow_lt_pow_left hi (by decide)
      _ = (8*s^3) * (b^(l+1))^3 := by ring
      _ < b^2 * (b^(l+1))^3 := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [len_eq_log hb' (by positivity), len_eq_log hb' (by positivity),
    Nat.log_eq_of_pow_le_of_lt_pow a c, Nat.log_eq_of_pow_le_of_lt_pow d e]
  omega

theorem sieve_lower {b l s : ℕ}
    (hs : 9 ≤ s) (hb : b = s^2) (hl : b = 5*l + 9) (he : Even b) :
    b^l ≤ (A b).card := by
  let f : ℕ → ℕ := fun x => (b-1)*((s+1)*b^l+x)
  have bp : 0 < b := by omega
  have hi : Function.Injective f := by
    intro i j eq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b-1) eq)
  have sub : (range (b^l)).image f ⊆ A b := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    replace hx := mem_range.mp hx
    have hcoef : s*b + (s+1) ≤ b*(s+1) := by nlinarith
    have hlower : s*b ≤ (b-1)*(s+1) := by
      rw [Nat.sub_mul, one_mul]
      omega
    have lo : s*b^(l+1) ≤ f x := by
      rw [pow_succ', ← mul_assoc]
      exact (Nat.mul_le_mul_right _ hlower).trans (by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have hu : f x < 2*s*b^(l+1) := by
      calc
        _ < (b-1)*((s+1)*b^l+b^l) :=
          Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hx _) (by omega)
        _ = (b-1)*((s+2)*b^l) := by ring
        _ ≤ b*((2*s)*b^l) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    rw [mem_sieveRoots (by omega) (by decide)]
    refine ⟨band_length hs hb hl lo hu, ?_⟩
    have hd : b-1 ∣ f x := dvd_mul_right _ _
    have hz : (f x)^2 + (f x)^3 ≡ 0 [MOD b-1] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_add (dvd_pow hd (by decide)) (dvd_pow hd (by decide)))
    have hev : b = 2 * (b / 2) := by
      obtain ⟨k,hk⟩ := he
      omega
    apply hz.trans
    symm
    apply Nat.modEq_zero_iff_dvd.mpr
    have H : b*(b-1)/2 = (b/2)*(b-1) := by
      conv => lhs; lhs; lhs; rw [hev]
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [H]
    exact dvd_mul_left _ _
  simpa [card_image_of_injective _ hi] using card_le_card sub

theorem big_square_base (B : ℕ) :
    ∃ b : ℕ, b ∈ powTwoFamily ∧ B ≤ b ∧ b^(rootLen b-2) ≤ (A b).card := by
  let t := B + 3
  let b := 2^(4*t+2)
  let s := 2^(2*t+1)
  have hs : 9 ≤ s := by
    have h : 2^4 ≤ s := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
    omega
  have hb : b = s^2 := by unfold b s; rw [← pow_mul]; congr 1; omega
  have hlarge : B ≤ b := by
    have h := Nat.lt_two_pow_self (n := 4*t+2)
    change B ≤ 2^(4*t+2)
    have : B ≤ t := by unfold t; omega
    omega
  have h9 : 9 ≤ b := by nlinarith
  have hm : b % 5 = 4 := by
    unfold b
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have he : Even b := by
    unfold b
    rw [pow_succ]
    exact even_two.mul_left _
  refine ⟨b, ⟨4*t+2, by unfold t; omega, by omega, rfl⟩, hlarge, ?_⟩
  apply sieve_lower hs hb _ he
  unfold rootLen
  omega

end Niceness.Audit
