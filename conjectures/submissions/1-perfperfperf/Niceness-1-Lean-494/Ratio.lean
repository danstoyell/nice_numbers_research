import Consequences

/-!
# The factor of four

All distributional conclusions here assume the uniform count estimate.
The relative error makes sense even if the sieve is empty. For the limit
of ordinary quotients we also prove eventual positivity of the denominator.
-/

namespace Niceness.Audit
open Filter
open scoped Topology

/-- A uniform error for the individual profiles gives a relative comparison
of the two actual counts. No division by an observed count is needed. -/
theorem ratio_relative_error (h : UniformCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
      |4 * (Q b 2 3 1 : ℝ) - (swaps b).card * (Q b 2 3 0 : ℝ)| ≤
        ε * (swaps b).card * (Q b 2 3 0 : ℝ) := by
  let δ := min (1/2) (ε/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨B, hB⟩ := aggregate_error h δ hδ
  refine ⟨B, ?_⟩
  intro b hb hbig
  obtain ⟨h₀, h₁⟩ := hB b hb hbig
  have hM : 0 ≤ mainTerm b := by
    have hp := (abs_nonneg _).trans h₀
    exact nonneg_of_mul_nonneg_right hp hδ
  have hM' : mainTerm b ≤ 2 * (Q b 2 3 0 : ℝ) := by
    have hhalf : δ ≤ 1/2 := min_le_left _ _
    linarith [(abs_le.mp h₀).1, mul_le_mul_of_nonneg_right hhalf hM]
  have herr : 2 * (δ * mainTerm b) ≤ ε * (Q b 2 3 0 : ℝ) := by
    have hsmall : δ ≤ ε/4 := min_le_right _ _
    linarith [mul_le_mul hsmall hM' hM (by positivity : 0 ≤ ε/4)]
  have hs := Nat.cast_nonneg (α := ℝ) (swaps b).card
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp h₀).1 hs
  have hhi := mul_le_mul_of_nonneg_left (abs_le.mp h₀).2 hs
  have hcomp := mul_le_mul_of_nonneg_left herr hs
  obtain ⟨h₁lo, h₁hi⟩ := abs_le.mp h₁
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi, h₁lo, h₁hi, hcomp]

private theorem mainTerm_pos {b : ℕ} (hb : 4 ≤ b) (ha : 0 < (A b).card) :
    0 < mainTerm b := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have h₁ : 0 < (b : ℝ) - 1 := sub_pos.mpr hb'
  have h₂ := Nat.factorial_pos b
  unfold mainTerm
  positivity

theorem ratio_counts_pos (h : UniformCount) :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → 0 < (A b).card →
      0 < Q b 2 3 0 ∧ 0 < Q b 2 3 1 := by
  obtain ⟨B, hB⟩ := aggregate_error h (1/2) (by norm_num)
  refine ⟨max B 4, ?_⟩
  intro b hf hb ha
  have ⟨h₀, h₁⟩ := hB b hf (by omega)
  have hM := mainTerm_pos (by omega : 4 ≤ b) ha
  have hs : 0 < (swaps b).card := by
    rw [card_swaps]
    exact Nat.mul_pos (by omega) (by omega)
  have hp : 0 < ((swaps b).card : ℝ) * mainTerm b := by positivity
  have hq : 0 < (Q b 2 3 0 : ℝ) := by linarith [(abs_le.mp h₀).1]
  have hr : 0 < (Q b 2 3 1 : ℝ) := by linarith [(abs_le.mp h₁).1]
  exact ⟨by exact_mod_cast hq, by exact_mod_cast hr⟩

/-- This is m(m−1)Q₀/Q₁ by card_swaps. -/
noncomputable def observedRatio (b : ℕ) : ℝ :=
  (swaps b).card * (Q b 2 3 0 : ℝ) / (Q b 2 3 1 : ℝ)

theorem ratio_four (h : UniformCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → 0 < (A b).card →
      |observedRatio b - 4| < ε := by
  let δ := min (1/2) (ε/16)
  obtain ⟨B, hB⟩ := ratio_relative_error h δ (lt_min (by norm_num) (by positivity))
  obtain ⟨C, hC⟩ := ratio_counts_pos h
  refine ⟨max B C, ?_⟩
  intro b hf hb ha
  have hr : 0 < (Q b 2 3 1 : ℝ) := by exact_mod_cast (hC b hf (by omega) ha).2
  let x := ((swaps b).card : ℝ) * Q b 2 3 0
  have hx : 0 ≤ x := by unfold x; positivity
  have hcmp : |4 * (Q b 2 3 1 : ℝ) - x| ≤ δ * x := by
    simpa only [x, mul_assoc] using hB b hf (by omega)
  have hhalf : δ ≤ 1/2 := min_le_left _ _
  have hsmall : δ ≤ ε/16 := min_le_right _ _
  have hx' : x ≤ 8 * (Q b 2 3 1 : ℝ) := by
    linarith [(abs_le.mp hcmp).1, mul_le_mul_of_nonneg_right hhalf hx]
  have hnum : |4 * (Q b 2 3 1 : ℝ) - x| < ε * Q b 2 3 1 := by
    linarith [mul_le_mul hsmall hx' hx (by positivity : 0 ≤ ε/16), mul_pos hε hr]
  have hid : observedRatio b - 4 = -(4 * (Q b 2 3 1 : ℝ) - x) / Q b 2 3 1 := by
    change x / (Q b 2 3 1 : ℝ) - 4 = _
    field_simp
    ring
  rwa [hid, abs_div, abs_neg, abs_of_pos hr, div_lt_iff₀ hr]

def ratioBases : Set ℕ := {b | b ∈ powTwoFamily ∧ 0 < (A b).card}

/-- The set of bases used for the quotient is unbounded unconditionally. -/
theorem ratio_bases_neBot : (atTop ⊓ 𝓟 ratioBases).NeBot := by
  apply inf_principal_neBot_iff.mpr
  intro U hU
  obtain ⟨B, hB⟩ := mem_atTop_sets.mp hU
  obtain ⟨b, hf, hb, ha⟩ := big_square_base (max B 1)
  have hp : 0 < b := by omega
  exact ⟨b, hB b (by omega), hf, (pow_pos hp _).trans_le ha⟩

theorem ratio_tendsto_four (h : UniformCount) :
    Tendsto observedRatio (atTop ⊓ 𝓟 ratioBases) (𝓝 4) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := ratio_four h ε hε
  rw [eventually_inf_principal, eventually_atTop]
  exact ⟨B, fun b hb hf => by
    rw [Real.dist_eq]
    exact hB b hf.1 hb hf.2⟩

/- The nonempty-sieve proviso can be removed on the full family.
We construct a root in each of the three length bands. -/

private theorem scaled_len {b t u e : ℕ} (l : ℕ) (hb : 1 < b)
    (lo : b^u ≤ t^e) (hi : t^e < b^(u+1)) :
    len b ((t * b^l)^e) = u + l*e + 1 := by
  have h₁ : b^(u+l*e) ≤ (t * b^l)^e := by
    rw [mul_pow, ← pow_mul, pow_add]
    exact Nat.mul_le_mul_right _ lo
  have h₂ : (t * b^l)^e < b^(u+l*e+1) := by
    rw [mul_pow, ← pow_mul, show u+l*e+1 = (u+1) + l*e by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hi (by positivity)
  have ht := (pow_pos (by omega : 0 < b) _).trans_le h₁
  rw [len_eq_log hb ht.ne', Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]

private theorem scaled_sieve {b t u v l : ℕ} (hb : 1 < b) (he : Even b)
    (ht : b-1 ∣ t) (hsize : b = 5*l + u + v + 2)
    (hs : b^u ≤ t^2) (hs' : t^2 < b^(u+1)) (hc : b^v ≤ t^3) (hc' : t^3 < b^(v+1)) :
    0 < (A b).card := by
  refine Finset.card_pos.mpr ⟨t * b^l, ?_⟩
  rw [mem_sieveRoots hb (by decide)]
  constructor
  · rw [scaled_len l hb hs hs', scaled_len l hb hc hc']
    omega
  · have hd : b-1 ∣ t * b^l := dvd_mul_of_dvd_left ht _
    have hz : (t*b^l)^2 + (t*b^l)^3 ≡ 0 [MOD b-1] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_add (dvd_pow hd (by decide)) (dvd_pow hd (by decide)))
    apply hz.trans
    symm
    apply Nat.modEq_zero_iff_dvd.mpr
    have he' : b = 2 * (b / 2) := by obtain ⟨k,hk⟩ := he; omega
    have H : b*(b-1)/2 = (b/2)*(b-1) := by
      conv => lhs; lhs; lhs; rw [he']
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [H]
    exact dvd_mul_left _ _

private theorem sieve_two_mod_five {b : ℕ} (hb : 512 ≤ b) (he : Even b)
    (hm : b % 5 = 2) : 0 < (A b).card := by
  let t := (b-1)*2
  have lo : b ≤ t := by unfold t; omega
  have hi : t ≤ 2*b := by unfold t; omega
  apply scaled_sieve (t := t) (l := (b-7)/5) (u := 2) (v := 3) (by omega)
    he (dvd_mul_right _ _) (by omega)
  · exact Nat.pow_le_pow_left lo _
  · calc
      _ ≤ (2*b)^2 := Nat.pow_le_pow_left hi _
      _ < b^(2+1) := by
        rw [mul_pow, pow_succ' b 2]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · exact Nat.pow_le_pow_left lo _
  · calc
      _ ≤ (2*b)^3 := Nat.pow_le_pow_left hi _
      _ < b^(3+1) := by
        rw [mul_pow, pow_succ' b 3]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

private theorem sieve_three_mod_five {b c : ℕ} (hb : 512 ≤ b) (he : Even b)
    (hm : b % 5 = 3) (hbc : b = 2*c^2) : 0 < (A b).card := by
  have hc : 16 ≤ c := by
    by_contra! h
    have := Nat.pow_le_pow_left (show c ≤ 15 by omega) 2
    omega
  let t := (b-1)*c
  have lo : c^3 ≤ t := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hi : t < b*c := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have cs : c^2 ≤ c^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have cb : b ≤ c^3 := by
    rw [hbc, pow_succ' c 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have sq : t^2 < b^3 := by
    calc
      _ < (b*c)^2 := Nat.pow_lt_pow_left hi (by decide)
      _ < b^3 := by
        rw [mul_pow, pow_succ b 2]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  apply scaled_sieve (t := t) (l := (b-8)/5) (u := 2) (v := 4) (by omega)
    he (dvd_mul_right _ _) (by omega)
  · exact Nat.pow_le_pow_left (cb.trans lo) _
  · exact sq
  · calc
      _ = 16*c^8 := by rw [hbc]; ring
      _ ≤ c*c^8 := Nat.mul_le_mul_right _ hc
      _ = (c^3)^3 := by ring
      _ ≤ t^3 := Nat.pow_le_pow_left lo _
  · have hcb : c ≤ b := by nlinarith
    have ht : t < b^2 := hi.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_left _ hcb)
    calc
      _ = t^2*t := pow_succ _ _
      _ < b^3 * b^2 := Nat.mul_lt_mul_of_lt_of_lt sq ht
      _ = _ := by ring

private theorem mod_five_pow_two (k : ℕ) : 2^k % 5 = 2^(k % 4) % 5 := by
  calc
    _ = (2^(4*(k/4)+k%4)) % 5 := by rw [show 4*(k/4)+k%4 = k by omega]
    _ = _ := by rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

theorem sieve_pos_on_family {b : ℕ} (hf : b ∈ powTwoFamily) (hb : 512 ≤ b) :
    0 < (A b).card := by
  obtain ⟨k, hk, hnd, hpow⟩ := hf
  have he : Even b := by rw [hpow]; exact even_two.pow_of_ne_zero (by omega)
  have hm : b % 5 = 2^(k % 4) % 5 := by rw [hpow, mod_five_pow_two]
  let c := 2^(k/2)
  have hc : c^2 = 2^(2*(k/2)) := by unfold c; rw [← pow_mul, mul_comm]
  rcases show k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 by omega with h | h | h
  · exact sieve_two_mod_five hb he (by rw [hm, h]; decide)
  · have hbc : b = c^2 := by rw [hpow, hc, show 2*(k/2) = k by omega]
    have hc' : 9 ≤ c := by
      by_contra! h'
      have := Nat.pow_le_pow_left (show c ≤ 8 by omega) 2
      omega
    have hm' : b % 5 = 4 := by rw [hm, h]; decide
    have hs := sieve_lower (l := (b-9)/5) hc' hbc (by omega) he
    exact (pow_pos (by omega : 0 < b) _).trans_le hs
  · have hbc : b = 2*c^2 := by
      rw [hpow, hc, ← pow_succ', show 2*(k/2)+1 = k by omega]
    exact sieve_three_mod_five hb he (by rw [hm, h]; decide) hbc

/-- The actual quotient tends to four on the entire stated family. -/
theorem ratio_tendsto_four_on_family (h : UniformCount) :
    Tendsto observedRatio (atTop ⊓ 𝓟 powTwoFamily) (𝓝 4) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := ratio_four h ε hε
  rw [eventually_inf_principal, eventually_atTop]
  refine ⟨max B 512, ?_⟩
  intro b hb hf
  rw [Real.dist_eq]
  exact hB b hf (by omega) (sieve_pos_on_family hf (by omega))

end Niceness.Audit
