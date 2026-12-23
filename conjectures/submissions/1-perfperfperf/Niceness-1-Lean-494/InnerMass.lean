import LowCoeff
noncomputable section
namespace Niceness.SparseWork
open Finset Real C3 Audit.Joint
open scoped ComplexConjugate
variable {b a m ℓ k Z : ℕ} {p : Params}

theorem card_low (hb : 1 < b) (hz : 0 < Z) (m : ℕ) :
    ((smallAL (b^m) Z).card:ℝ) ≤ (b:ℝ)^6*Z^3 := by
  obtain ⟨hu,uu⟩ := sizeAL hb (by positivity : 0 < 4*Z^2)
  obtain ⟨hv,vv⟩ := sizeAL hb (by positivity : 0 < 4*Z)
  have h := chargeAL (m := m) (by omega : 0 < b) hz hu hv
    (fun _ _ => 1) (fun _ _ => 1) (by simp) (by simp) (by simp)
  simp only [prod_const_one,sum_const,nsmul_eq_mul,mul_one,card_range,prod_const] at h
  apply h.trans
  apply le_trans _ (spaceAL hb _ _ uu vv)
  apply pow_le_pow_right₀ (by exact_mod_cast hb.le : (1:ℝ) ≤ b)
  apply (card_union_le _ _).trans
  rw [card_range,Nat.card_Ico]
  omega

theorem sample_l2 (hf : b ∈ powTwoFamily) (hb : 1 < b)
    (hl : (height p b+1)^4 ≤ b^ℓ) (s : ℕ) {f : Masks} (hc : cap b f) :
    (∑ u ∈ fractions p b, ‖sampleAK b ℓ f (freq u * b^s)‖^2) ≤ 2 := by
  let c := fun i : Fin (b^ℓ) => digitsAJ b ℓ f i.val
  have cap' : (∑ i, ‖c i‖^2) ≤ (↑(b^ℓ:ℕ):ℝ) := by
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => pow_le_one₀
      (norm_nonneg _) (cap_digits (by omega) hc ℓ i.val))).trans
    simp
  have hl2 := (Perm.large_sieve hf hl s c).trans
    (mul_le_mul_of_nonneg_left cap' (by positivity))
  have he (u : Fraction) :
      ‖sampleAK b ℓ f (freq u * b^s)‖^2 =
        ‖∑ i, c i * wave (-(freq u*(b:ℝ)^s*i.val))‖^2 / (↑(b^ℓ:ℕ):ℝ)^2 := by
    rw [sampleAK,norm_div,Complex.norm_natCast,div_pow,← Fin.sum_univ_eq_sum_range]
    simp only [← turn_neg]; rfl
  rw [sum_congr rfl (fun i _ => he i),← sum_div]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (↑(b^ℓ:ℕ):ℝ)^2)]
  exact hl2.trans_eq (by ring)

theorem sample_l1 (hf : b ∈ powTwoFamily) (hb : 1 < b) (hl : (height p b+1)^4 ≤ b^ℓ)
    (hm : 2*ℓ ≤ m) {f : Masks} (hc : cap b f) :
    (∑ θ ∈ spectrum p b, ‖sampleAK b m f θ‖) ≤ 2 := by
  have hin : Set.InjOn Audit.Joint.freq ↑(fractions p b) := by
    intro u hu v hv eq
    have a := fraction_props hf hu
    have c := fraction_props hf hv
    exact reduced_unique a.1 c.1 a.2.1 c.2.1 eq
  rw [spectrum,sum_image hin]
  have h1 := sample_l2 hf hb hl 0 hc
  simp only [pow_zero,mul_one] at h1
  have hl' := hl.trans (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : ℓ ≤ m-ℓ))
  have h2 := sample_l2 hf hb hl' ℓ (f := fun i => f (ℓ+i)) (fun i => hc (ℓ+i))
  have le (u : Fraction) (_ : u ∈ fractions p b) :
      ‖sampleAK b m f (freq u)‖ ≤ (‖sampleAK b ℓ f (freq u)‖^2 +
        ‖sampleAK b (m-ℓ) (fun i => f (ℓ+i)) (freq u * b^ℓ)‖^2)/2 := by
    have he := sample_split (by omega : 0 < b) ℓ (m-ℓ) f (freq u)
    rw [Nat.add_sub_of_le (by omega : ℓ ≤ m)] at he
    rw [he,norm_mul]
    nlinarith [sq_nonneg (‖sampleAK b ℓ f (freq u)‖ -
        ‖sampleAK b (m-ℓ) (fun i => f (ℓ+i)) (freq u * b^ℓ)‖)]
  apply (sum_le_sum le).trans
  rw [← sum_div,sum_add_distrib]
  linarith

end Niceness.SparseWork
