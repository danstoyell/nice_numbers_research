import TokenKernel

/-! Exact legal power lengths and available guard widths. -/
noncomputable section
namespace Niceness.Audit.Joint
open Filter
open scoped Topology

theorem power_length_le {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) {j : ℕ} (hj : j ≠ 0) :
    len b (n^j) ≤ j * len b n := by
  have h := Nat.pow_lt_pow_left (lt_pow_len hb n) hj
  rw [← pow_mul, mul_comm (len b n) j] at h
  rw [len_eq_log hb (pow_ne_zero _ hn)]
  exact Nat.log_lt_of_lt_pow (pow_ne_zero _ hn) h

theorem root_size {b n : ℕ} (hb : 2 ≤ b) (hn : n ∈ A b) :
    n ≠ 0 ∧ len b n = rootLen b := by
  have h := ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1
  have hn0 : n ≠ 0 := by
    intro he
    simp [he, len] at h
    omega
  refine ⟨hn0,?_⟩
  have u := power_length_le hb hn0 (j := 2) (by decide)
  have v := power_length_le hb hn0 (j := 3) (by decide)
  have s := len_pow_ge hb hn0 2
  have t := len_pow_ge hb hn0 3
  unfold rootLen
  omega

/-- The two powers of a single root must give the same sixth power. -/
theorem power_length_cross {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    3 * len b (n^2) ≤ 2 * len b (n^3) + 2 ∧
    2 * len b (n^3) ≤ 3 * len b (n^2) + 1 := by
  have a := power_length_le hb (pow_ne_zero 2 hn) (j := 3) (by decide)
  have c := power_length_le hb (pow_ne_zero 3 hn) (j := 2) (by decide)
  have d := len_pow_ge hb (pow_ne_zero 2 hn) 3
  have e := len_pow_ge hb (pow_ne_zero 3 hn) 2
  have eq : (n^2)^3 = (n^3)^2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 3]
  rw [eq] at a d
  omega

theorem legal_bands {b n : ℕ} (hf : b ∈ powTwoFamily) (hn : n ∈ A b) :
    let L := rootLen b
    (5*L = b+1 ∧ len b (n^2) = 2*L ∧ len b (n^3) = 3*L-1) ∨
    (5*L = b+2 ∧ len b (n^2) = 2*L-1 ∧ len b (n^3) = 3*L-1) ∨
    (5*L = b+3 ∧ len b (n^2) = 2*L-1 ∧ len b (n^3) = 3*L-2) := by
  obtain ⟨k,hk,_,hpow⟩ := hf
  have hb : 2 ≤ b := by rw [hpow]; have := Nat.lt_two_pow_self (n := k); omega
  have hd : ¬ 5 ∣ b := by
    rw [hpow]
    intro h
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h
    norm_num at this
  obtain ⟨hn0,hL⟩ := root_size hb hn
  have h := ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1
  have hc := power_length_cross hb hn0
  have u := power_length_le hb hn0 (j := 2) (by decide)
  have v := power_length_le hb hn0 (j := 3) (by decide)
  have s := len_pow_ge hb hn0 2
  have t := len_pow_ge hb hn0 3
  have hpos : 0 < len b n := by rw [len_eq_log hb hn0]; omega
  have hne : b ≠ 5 * rootLen b := fun hh => hd ⟨_,hh⟩
  dsimp only
  omega

theorem has_room {p : Params} (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    {b n : ℕ} (hf : b ∈ powTwoFamily) (hn : n ∈ A b) : Room p b n := by
  have hg : 2 * guard p b ≤ rootLen b := by
    have h : ((guard p b):ℝ) ≤ 3*p.η*(rootLen b:ℝ) := Nat.floor_le (by positivity)
    have h' : 2 * ((guard p b):ℝ) ≤ rootLen b := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (rootLen b))]
    exact_mod_cast h'
  have hd := legal_bands hf hn
  unfold Room
  dsimp only at hd
  omega

def Mixing (p : Params) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    ∀ n ∈ A b, ∀ t : Target b, 0 < assignments p b n t →
      |tokenSum p b n t - mainPerInjection b (exteriorSize p b)| ≤
        δ * mainPerInjection b (exteriorSize p b)

theorem from_three_estimates (p : Params) (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (hd : Discrepancy p) (hm : Mixing p) (he : ExteriorEstimate p) :
    Niceness.conj1 ∧ Tendsto observedRatio (atTop ⊓ 𝓟 powTwoFamily) (𝓝 4) := by
  refine from_tokens p hd ?_ he
  intro δ hδ
  obtain ⟨B,hB⟩ := hm δ hδ
  exact ⟨B,fun b hf hb n hn => ⟨has_room h0 h1 hf hn,hB b hf hb n hn⟩⟩

end Niceness.Audit.Joint
