import ManyWeyl

/-! # A positive finite majorant on prescribed near-integer positions -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint Joint.Perm
open scoped Classical

variable {I : Type} [Fintype I] {b m j H : ℕ}

def byEdge (H : ℕ) (x : ℝ) : Prop := ∃ p : ℤ, 16*H*|x-p| ≤ 1

theorem edge_of_fract {x : ℝ} (h : Int.fract x < 1/(16*H) ∨ 1 - 1/(16*H) < Int.fract x)
    (hp : 0 < H) : byEdge H x := by
  have ht := Int.fract_nonneg x
  have hu := Int.fract_lt_one x
  rcases h with h|h
  · refine ⟨⌊x⌋,?_⟩
    rw [←Int.fract,abs_of_nonneg ht,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h |>.le
  · refine ⟨⌊x⌋+1,?_⟩
    rw [show x - ((⌊x⌋+1:ℤ):ℝ) = -(1-Int.fract x) by
      rw [Int.fract]; push_cast; ring,abs_neg,abs_of_pos (by linarith),mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp (by linarith : 1-Int.fract x < 1/(16*H)) |>.le

theorem signal_low {x : ℝ} (h : byEdge H x) :
    (H:ℝ)/2 ≤ ‖∑ i : Fin H, wave (i.val*x)‖ := by
  obtain ⟨p,hp⟩ := h
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have h₀ : ∑ _ : Fin H, (1/2:ℝ) = H / (2:ℝ) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [←h₀]
  apply sum_le_sum
  intro i _
  have ht := wave_close (i.val*x) (i.val*(p:ℝ))
  rw [show wave (i.val*(p:ℝ)) = 1 by exact_mod_cast wave_integer (i.val*p),
    ←mul_sub,abs_mul,Nat.abs_cast] at ht
  have hu := Complex.re_le_norm (1 - wave (i.val*x))
  rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hu
  linarith [mul_le_mul_of_nonneg_right (show (i.val:ℝ) ≤ H by exact_mod_cast i.isLt.le)
    (abs_nonneg (x-p))]

theorem mode_product {a : I → ℕ} (hat : ∀ i, a i ≤ m) (hb : 0 < b)
    (j n H : ℕ) :
    (∑ u : I → Fin H, mode b m j a u n) =
      ∏ i, ∑ d : Fin H, wave (d.val*((n:ℝ)^j/(b:ℝ)^(m-a i))) := by
  classical
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [mode,pack,Nat.cast_sum,sum_mul,sum_div,wave_sum]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    show (b:ℝ)^m = (b:ℝ)^(a i)*(b:ℝ)^(m-a i) by rw [←pow_add,Nat.add_sub_of_le (hat i)]]
  field_simp

theorem signal_product {a : I → ℕ} (hat : ∀ i, a i ≤ m) (hb : 0 < b) {n : ℕ}
    (h : ∀ i, byEdge H ((n:ℝ)^j/(b:ℝ)^(m-a i))) :
    ((H:ℝ)/2)^Fintype.card I ≤ ‖∑ u : I → Fin H, mode b m j a u n‖ := by
  rw [mode_product hat hb,norm_prod]
  simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ)
    (f := fun _ : I => (H:ℝ)/2) (fun _ _ => by positivity) (fun i _ => signal_low (h i))

end Niceness.Audit.Many
