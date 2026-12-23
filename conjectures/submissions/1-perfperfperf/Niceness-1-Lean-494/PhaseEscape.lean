import SeparationPair
noncomputable section
namespace Niceness.Audit.Joint
open Finset

def Spaced (b H : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ H ∧ b.Coprime q ∧
    (∃ c : ℤ, (q:ℝ)*x = c) ∧ ¬ ∃ j : ℤ, x = j

theorem spaced_gap {b H : ℕ} {x : ℝ} (hx : Spaced b H x) (s : ℕ) (j : ℤ) :
    1 ≤ (H:ℝ) * |x * (b:ℝ)^s - j| := by
  obtain ⟨q,hq,hle,hcop,⟨c,hc⟩,hne⟩ := hx
  have hn : c * (b:ℤ)^s - (q:ℤ)*j ≠ 0 := by
    intro h
    have hd : (q:ℤ) ∣ c * (b:ℤ)^s := ⟨j,sub_eq_zero.mp h⟩
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hd
    obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr ((hcop.pow_left s).symm.dvd_of_dvd_mul_right hd)
    apply hne
    refine ⟨t,mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0) ?_⟩
    rw [hc]
    exact_mod_cast ht
  have hh : 1 ≤ |(c:ℝ) * (b:ℝ)^s - (q:ℝ)*j| := by exact_mod_cast Int.one_le_abs hn
  rw [← hc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (abs_nonneg _))

theorem phase_escape {b H : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Spaced b H x)
    (s ℓ : ℕ) (hℓ : H ≤ b^ℓ) :
    ∃ i, s ≤ i ∧ i ≤ s+ℓ ∧ ∀ z : ℤ, 1 / 10 ≤ |x * (b:ℝ)^i - z| * b := by
  by_contra! h
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h' : ∀ i : ℕ, ∃ z : ℤ, s ≤ i → i ≤ s+ℓ → |x * (b:ℝ)^i - z| * b < 1/10 := by
    intro i
    by_cases hi : s ≤ i ∧ i ≤ s+ℓ
    · obtain ⟨z,hz⟩ := h i hi.1 hi.2
      exact ⟨z,fun _ _ => hz⟩
    · exact ⟨0,by intro h1 h2; omega⟩
  choose z hz using h'
  let f := fun i : ℕ => x * (b:ℝ)^i - z i
  have hsmall : ∀ i, s ≤ i → i ≤ s+ℓ → |f i| < 1/10 := by
    intro i hi hj
    have ht : |f i| * b < 1/10 := hz i hi hj
    nlinarith [abs_nonneg (f i)]
  have hstep : ∀ i, s ≤ i → i < s+ℓ → f (i+1) = f i * b := by
    intro i hi hj
    have hdiff : f i * b - f (i+1) = ((z (i+1) - (z i) * (b:ℤ) : ℤ):ℝ) := by
      simp only [f, pow_succ]; push_cast; ring
    have he : z (i+1) - (z i) * (b:ℤ) = 0 := by
      by_contra hne
      have hu : 1 ≤ |((z (i+1) - (z i) * (b:ℤ) : ℤ):ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      rw [← hdiff] at hu
      have hw := hu.trans (abs_sub _ _)
      rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ b from Nat.cast_nonneg b)] at hw
      have ht : |f i| * b < 1/10 := hz i hi hj.le
      linarith [hsmall (i+1) (by omega) hj]
    rw [he,Int.cast_zero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  have hpow : ∀ k ≤ ℓ, f (s+k) = f s * (b:ℝ)^k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hstep _ (by omega) (by omega), ih (by omega), pow_succ, mul_assoc]
  have ht := hsmall (s+ℓ) (by omega) le_rfl
  rw [hpow ℓ le_rfl, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^ℓ)] at ht
  have hlow : 1 ≤ (H:ℝ) * |f s| := spaced_gap hx s (z s)
  have hcast : (H:ℝ) ≤ (b:ℝ)^ℓ := by exact_mod_cast hℓ
  nlinarith [mul_le_mul_of_nonneg_left hcast (abs_nonneg (f s))]

end Niceness.Audit.Joint
