import Compatibility
/-!
# Counting the common digit-sum frequencies in the actual Fourier kernel

The set difference uses reduced rational representatives, exactly the
ones appearing in Joint.fractions. No Fourier estimates enter this file.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Finset Real

abbrev Fraction := ℕ × ℕ
abbrev FreqPair := Fraction × Fraction

def rep (q a : ℕ) : Fraction :=
  (a / Nat.gcd a q, q / Nat.gcd a q)

theorem freq_rep {q a : ℕ} (hq : 0 < q) :
    freq (rep q a) = (a:ℝ)/q := by
  have hg : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right _ hq
  have hg' : (Nat.gcd a q : ℝ) ≠ 0 := by positivity
  simp only [rep, freq, Nat.cast_div (Nat.gcd_dvd_left a q) hg',
    Nat.cast_div (Nat.gcd_dvd_right a q) hg']
  field_simp

theorem rep_mem {p : Params} {b a : ℕ} (he : Even b)
    (hh : b-1 ≤ height p b) (ha : a < b-1) :
    rep (b-1) a ∈ fractions p b := by
  let q := b-1
  have hq : 0 < q := by unfold q; omega
  have ho : Odd q := by
    obtain ⟨k,hk⟩ := he
    exact ⟨k-1, by unfold q; omega⟩
  have hg : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
  have hlt := Nat.div_lt_div_of_lt_of_dvd hg ha
  have hle := (Nat.div_le_self q (Nat.gcd a q)).trans hh
  have ic := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hq)
  have io := ho.of_dvd_nat (Nat.div_dvd_of_dvd hg)
  change rep q a ∈ fractions p b
  simp only [rep, fractions, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega, by omega⟩,hlt,ic,Nat.odd_iff.mp io⟩

def diagonal (b : ℕ) : Finset FreqPair :=
  (range (b-1)).image (fun a => (rep (b-1) a, rep (b-1) a))

theorem diagonal_card (b : ℕ) : (diagonal b).card = b-1 := by
  unfold diagonal
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  have hq : 0 < b-1 := lt_of_le_of_lt (Nat.zero_le i) (mem_range.mp hi)
  have eq := congrArg (fun x : FreqPair => freq x.1) h
  change freq (rep (b-1) i) = freq (rep (b-1) j) at eq
  rw [freq_rep hq, freq_rep hq] at eq
  exact_mod_cast (div_left_inj₀ (by positivity : ((b-1:ℕ):ℝ) ≠ 0)).mp eq

def allFrequencies (p : Params) (b : ℕ) := fractions p b ×ˢ fractions p b

def offDiagonal (p : Params) (b : ℕ) := allFrequencies p b \ diagonal b

theorem diagonal_subset {p : Params} {b : ℕ} (he : Even b)
    (hh : b-1 ≤ height p b) : diagonal b ⊆ allFrequencies p b := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have h := rep_mem he hh (mem_range.mp ha)
  exact mem_product.mpr ⟨h,h⟩

theorem height_large (p : Params) (hp : 1 ≤ p.C₀) (b : ℕ) : b-1 ≤ height p b := by
  unfold height
  apply le_trans (Nat.sub_le b 1)
  apply Nat.le_floor
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) b),
    Real.add_one_le_exp (p.C₀ * (b : ℝ))]

def term (y z : ℕ × ℕ) (r : FreqPair) : ℝ :=
  cos (2*π*(freq r.1 * ((y.1:ℝ)-z.1) + freq r.2 * ((y.2:ℝ)-z.2)))

theorem term_one {b : ℕ} {y z : ℕ × ℕ}
    (hc : z.1+z.2 ≡ y.1+y.2 [MOD b-1]) {r : FreqPair}
    (hr : r ∈ diagonal b) : term y z r = 1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  have hq : 0 < b-1 := lt_of_le_of_lt (Nat.zero_le a) (mem_range.mp ha)
  obtain ⟨j,hj⟩ := hc.dvd
  have he : (y.1:ℝ) + y.2 - ((z.1:ℝ)+z.2) = ((b-1:ℕ):ℝ) * j := by
    exact_mod_cast hj
  simp only [term, freq_rep hq]
  rw [← mul_add, show (y.1:ℝ)-z.1+(y.2-z.2) = ((b-1:ℕ):ℝ) * j by linarith]
  convert Real.cos_int_mul_two_pi ((a:ℤ)*j) using 2
  push_cast
  field_simp

theorem exact_kernel (p : Params) {b : ℕ} (he : Even b) (hh : b-1 ≤ height p b)
    (n : ℕ) {y z : ℕ × ℕ} (hc : z.1+z.2 ≡ y.1+y.2 [MOD b-1]) :
    kernel p b n y z =
      ((↑(b-1 : ℕ) : ℝ) + ∑ r ∈ offDiagonal p b, term y z r) /
        (b:ℝ)^(width p b n 2 + width p b n 3) := by
  have hs : (∑ r ∈ diagonal b, term y z r) = (↑(b-1 : ℕ) : ℝ) := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ h => term_one hc h),
      sum_const, diagonal_card, nsmul_eq_mul, mul_one]
  have eq := sum_sdiff (f := term y z) (diagonal_subset he hh)
  rw [hs, add_comm] at eq
  rw [offDiagonal, eq, allFrequencies, sum_product]
  rfl

def center (p : Params) (b n : ℕ) := (core p b n 2, core p b n 3)

def realError (p : Params) (b n : ℕ) (t : Target b) : ℝ :=
  ∑ r ∈ offDiagonal p b, ∑ e : Orders p b n t,
    term (center p b n) (asPair p b n (readOrder e)) r

theorem order_card {p : Params} {b n : ℕ} {t : Target b} (hb : 2 ≤ b) (he : Even b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t) :
    Fintype.card (Orders p b n t) = (b-exteriorSize p b).factorial := by
  unfold Orders
  rw [Fintype.card_embedding_eq, residual_card hb he hn hr hz,
      Nat.descFactorial_self, (size_facts p hb he hn hr t).2]

theorem token_formula {p : Params} {b n : ℕ} {t : Target b} (hb : 2 ≤ b) (he : Even b)
    (hh : b-1 ≤ height p b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t) :
    tokenSum p b n t - mainPerInjection b (exteriorSize p b) =
      realError p b n t / (b:ℝ)^(b-exteriorSize p b) := by
  have hw : width p b n 2 + width p b n 3 = b-exteriorSize p b := by
    have h := (size_facts p hb he hn hr t).2
    unfold Positions at h
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  have eq (e : Orders p b n t) :
      score p b n (readOrder e) =
        ((↑(b-1 : ℕ) : ℝ) + ∑ r ∈ offDiagonal p b,
            term (center p b n) (asPair p b n (readOrder e)) r) /
        (b:ℝ)^(b-exteriorSize p b) := by
    unfold score weight
    rw [exact_kernel p he hh n (order_mod hb he hn hr hz e), hw]
    rfl
  change (∑ e : Orders p b n t, score p b n (readOrder e)) - _ = _
  simp only [eq]
  rw [← sum_div, sum_add_distrib, sum_const, card_univ, order_card hb he hn hr hz,
      nsmul_eq_mul, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one, sum_comm,
      mainPerInjection, ← sub_div, mul_comm ((b:ℝ)-1), add_sub_cancel_left]
  rfl

theorem mixing_of_error {p : Params} {b n : ℕ} {t : Target b} (hb : 6 ≤ b) (he : Even b)
    (hh : b-1 ≤ height p b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    (herr : |realError p b n t| ≤ ((b-exteriorSize p b).factorial : ℝ)) :
    5 * |tokenSum p b n t - mainPerInjection b (exteriorSize p b)| ≤
      mainPerInjection b (exteriorSize p b) := by
  rw [token_formula (by omega) he hh hn hr hz, abs_div, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (b:ℝ)^(b-exteriorSize p b)), ← mul_div_assoc, mainPerInjection]
  have hbr : (6:ℝ) ≤ b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_right
    (mul_le_mul (by linarith) herr (abs_nonneg _) (by linarith)) (by positivity)

end Niceness.Audit.Joint
