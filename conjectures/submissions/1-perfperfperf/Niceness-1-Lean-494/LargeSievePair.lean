import LargeSieve
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

theorem large_sieve_pair {p : Params} {b ℓ : ℕ} (hf : b ∈ powTwoFamily) (_hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ) (s : ℕ) (c : Fin (b^ℓ) × Fin (b^ℓ) → ℂ) :
    (∑ r ∈ allFrequencies p b,
      ‖∑ y : Fin (b^ℓ) × Fin (b^ℓ), c y *
        wave (-(freq r.1 * (b:ℝ)^s * y.1.val + freq r.2 * (b:ℝ)^s * y.2.val))‖^2) ≤
      (2*(↑(b^ℓ:ℕ):ℝ))^2 * ∑ y, ‖c y‖^2 := by
  let f := fun u (j : Fin (b^ℓ)) => ∑ i : Fin (b^ℓ), c (i,j) * rowAt b ℓ s u i
  have eq (u v : Fraction) : (∑ y : Fin (b^ℓ) × Fin (b^ℓ), c y *
        wave (-(freq u * (b:ℝ)^s * y.1.val + freq v * (b:ℝ)^s * y.2.val))) =
      ∑ j, f u j * wave (-(freq v * (b:ℝ)^s * j.val)) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [f,rowAt,sum_mul,neg_add,wave_add,mul_assoc]
  rw [allFrequencies,sum_product]
  simp only [eq]
  apply (sum_le_sum (fun u _ => large_sieve hf hℓ s (f u))).trans
  rw [← mul_sum,sum_comm,sq,mul_assoc (2*_) (2*_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fintype.sum_prod_type,sum_comm (f := fun i j => ‖c (i,j)‖^2),mul_sum]
  exact sum_le_sum fun j _ => large_sieve hf hℓ s (fun i => c (i,j))

end Niceness.Audit.Joint.Perm
