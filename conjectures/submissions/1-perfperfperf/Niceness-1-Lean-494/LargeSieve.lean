import GramDual
import SparseSeries
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
open scoped ComplexConjugate

theorem separated_reduced {p : Params} {b : ℕ} (hf : b ∈ powTwoFamily) {u v : Fraction}
    (hu : u ∈ fractions p b) (hv : v ∈ fractions p b) (hne : u ≠ v) :
    Spaced b (height p b^2) (freq u - freq v) := by
  apply spaced_sub hf hu hv
  rintro ⟨i,hi⟩
  obtain ⟨hu1,hu2,_,_,hu3,hu4⟩ := fraction_props hf hu
  obtain ⟨hv1,hv2,_,_,hv3,hv4⟩ := fraction_props hf hv
  have h1 : (-1:ℝ) < i := by linarith
  have h2 : (i:ℝ) < 1 := by linarith
  have : (-1:ℤ) < i := by exact_mod_cast h1
  have : i < 1 := by exact_mod_cast h2
  rw [show i = 0 by omega,Int.cast_zero] at hi
  exact hne (reduced_unique hu1 hv1 hu2 hv2 (sub_eq_zero.mp hi))

theorem spaced_alphabet {b H : ℕ} {x : ℝ} (hx : Spaced b H x) (s N : ℕ) :
    ‖alphabet N (x * (b:ℝ)^s)‖ ≤ H := by
  let t := x * (b:ℝ)^s
  have hg : 1 ≤ (H:ℝ) * |t - round t| := spaced_gap hx s (round t)
  have hp : 0 < |t - round t| := by
    by_contra! h
    rw [le_antisymm h (abs_nonneg _),mul_zero] at hg
    norm_num at hg
  change ‖alphabet N t‖ ≤ H
  rw [alphabet_mod N (round t) (show t - (t - round t) = (round t:ℝ) by ring)]
  apply le_of_mul_le_mul_right _ hp
  linarith [alphabet_geom N (abs_sub_round t)]

theorem wave_star (x : ℝ) : conj (wave x) = wave (-x) := by
  simp only [wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]

def rowAt (b ℓ s : ℕ) (u : Fraction) (k : Fin (b^ℓ)) :=
  wave (-(freq u * (b:ℝ)^s * k.val))

theorem row_inner (b ℓ s : ℕ) (u v : Fraction) :
    (∑ k, rowAt b ℓ s u k * conj (rowAt b ℓ s v k)) =
      alphabet (b^ℓ) ((freq v - freq u)*(b:ℝ)^s) := by
  rw [alphabet,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [rowAt,rowAt,wave_star,← wave_add]
  congr 1
  ring

theorem large_sieve {p : Params} {b ℓ : ℕ} (hf : b ∈ powTwoFamily)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ) (s : ℕ) (c : Fin (b^ℓ) → ℂ) :
    (∑ u ∈ fractions p b, ‖∑ y, c y * wave (-(freq u * (b:ℝ)^s * y.val))‖^2) ≤
      2*(↑(b^ℓ:ℕ):ℝ) * ∑ y, ‖c y‖^2 := by
  apply gram_bound (F := rowAt b ℓ s) (D := (↑(height p b ^ 2:ℕ):ℝ)) (by positivity) _ _ _ c
  · have hm : (fractions p b).card ≤ (height p b + 1)^2 := by
      unfold fractions
      apply (card_filter_le _ _).trans
      rw [card_product,card_range,sq]
    have ha : (fractions p b).card * height p b ^ 2 ≤ b^ℓ := by
      apply le_trans _ hℓ
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact Nat.mul_le_mul hm (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    exact_mod_cast ha
  · intro i _
    rw [row_inner]
    exact alphabet_unit _ _
  · intro i hi j hj hij
    rw [row_inner]
    exact spaced_alphabet (separated_reduced hf hj hi (Ne.symm hij)) _ _

end Niceness.Audit.Joint.Perm
