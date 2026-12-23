import ClearDyadic
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint
open scoped ComplexConjugate

variable {p : Params} {b U V : ℕ}

/-- Normalized Fourier test and its weighted synthesis. -/
def probe (V : ℕ) (f : ℕ → ℂ) (x : ℝ) :=
  (∑ n ∈ range V, f n * conj (wave (x*n))) / V

def echo (V : ℕ) (u x : ℝ) := probe V (fun n => wave (u*n)) x

theorem probe_diff {x θ e : ℝ} (z : ℤ) (hv : 0 < V)
    (he : |x-(θ+z)| * V ≤ e) {f : ℕ → ℂ} (hf : ∀ i < V, ‖f i‖ ≤ 1) :
    ‖probe V f x - probe V f θ‖ ≤ 8*e := by
  rw [probe,probe,← sub_div, ← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity : (0:ℝ) < V)]
  apply (norm_sum_le _ _).trans
  rw [mul_comm (8*e)]
  have hb (i : ℕ) (hi : i ∈ range V) :
      ‖f i * conj (wave (x*i)) - f i * conj (wave (θ*i))‖ ≤ 8*e := by
    have hj : wave ((θ+z)*i) = wave (θ*i) := by
      apply Perm.wave_mod (z*i)
      push_cast; ring
    rw [← mul_sub,← map_sub,norm_mul,Complex.norm_conj,← hj]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hf i (mem_range.mp hi))).trans
    apply (Perm.wave_close _ _).trans
    rw [← sub_mul,abs_mul,Nat.abs_cast]
    have hu := (mul_le_mul_of_nonneg_left
      (show (i:ℝ) ≤ V by exact_mod_cast (mem_range.mp hi).le) (abs_nonneg (x-(θ+z)))).trans he
    linarith
  simpa only [sum_const,card_range,nsmul_eq_mul] using (sum_le_sum hb)

theorem probe_unit {f : ℕ → ℂ} (hv : 0 < V) (hf : ∀ i < V, ‖f i‖ ≤ 1) (x : ℝ) :
    ‖probe V f x‖ ≤ 1 := by
  rw [probe,norm_div,Complex.norm_natCast,div_le_one (by positivity : (0:ℝ) < V)]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,wave_norm,mul_one]
  exact (sum_le_sum (fun i hi => hf i (mem_range.mp hi))).trans (by simp)

theorem echo_eq (u x : ℝ) :
    echo V u x = Perm.alphabet V (u-x) / V := by
  simp only [echo,probe,Perm.alphabet,Perm.wave_star,← wave_add,sub_eq_add_neg,add_mul,neg_mul]

theorem echo_diag (hv : 0 < V) (x : ℝ) : echo V x x = 1 := by
  rw [echo_eq,sub_self]
  simp [Perm.alphabet,hv.ne']

theorem echo_off (hf : b ∈ powTwoFamily) {u x : ℝ}
    (hu : u ∈ spectrum p b) (hx : x ∈ spectrum p b) (hne : u ≠ x) :
    ‖echo V u x‖ ≤ (height p b:ℝ)^2 / V := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  rw [echo_eq,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [pow_zero,mul_one,Nat.cast_pow] using
    Perm.spaced_alphabet (Perm.separated_reduced hf hi hj (fun e => hne (congrArg freq e))) 0 V

theorem spectrum_size (p : Params) (b : ℕ) :
    (spectrum p b).card ≤ (height p b+1)^2 := by
  apply card_image_le.trans
  unfold fractions
  apply (card_filter_le _ _).trans
  rw [card_product,card_range,sq]

end Niceness.SparseWork
