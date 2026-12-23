import ManySignal

/-! # An explicit exceptional count on a prescribed family of places -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint
open scoped Classical

variable {I : Type} [Fintype I] {b m j H N r : ℕ} {X : ℝ}

theorem mean_square {J : Type} [Fintype J] (f : J → ℕ → ℂ) (hf : ∀ i z, ‖f i z‖ = 1)
    {E : ℝ} (he : 0 ≤ E)
    (h : ∀ i k, i ≠ k → ‖∑ n ∈ range N, f i n * star (f k n)‖ ≤ E) :
    ∑ n ∈ range N, ‖∑ i, f i n‖^2 ≤
      (Fintype.card J:ℝ)*N + (Fintype.card J:ℝ)^2*E := by
  have entry (i k : J) :
      ‖∑ n ∈ range N, f i n * star (f k n)‖ ≤ (if i = k then (N:ℝ) else 0) + E := by
    split
    · subst k
      apply le_trans _ (le_add_of_nonneg_right he)
      apply (norm_sum_le _ _).trans
      simp [hf]
    · rename_i hn
      rw [zero_add]
      exact h _ _ hn
  have eq : ((∑ n ∈ range N, ‖∑ i, f i n‖^2 : ℝ):ℂ) =
      ∑ i, ∑ k, ∑ n ∈ range N, f i n * star (f k n) := by
    simp only [Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,
      sum_mul_sum,Complex.star_def]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [← Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _ :
      0 ≤ ∑ n ∈ range N, ‖∑ i, f i n‖^2),eq]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i : J, ∑ k : J, ((if i = k then (N:ℝ) else 0)+E))
    (sum_le_sum (fun i _ => (norm_sum_le _ _).trans (sum_le_sum (fun k _ => entry i k))))
  simp [sum_add_distrib,sq,mul_assoc]

def selected (N b m j H : ℕ) (a : I → ℕ) : Finset ℕ :=
  (range N).filter fun n => ∀ i, byEdge H ((n:ℝ)^j/(b:ℝ)^(m-a i))

theorem count_fixed {a : I → ℕ} (ha : Function.Injective a)
    (lo : ∀ i, r ≤ a i) (hi : ∀ i, a i + r ≤ m)
    (hb : 400000000 ≤ b) (hh : H ≤ b)
    (hN : 0 < N) (hj : j = 2 ∨ j = 3) (hm : b^m = N^j)
    (hX : Real.exp b ≤ X) (hu : X ≤ (N:ℝ)^3)
    (hx : X ≤ ((b^r:ℕ):ℝ)) (hx' : 2*X*(Fintype.card I * (H:ℝ)) ≤ ((b^r:ℕ):ℝ))
    (hA : 2*X ≤ ((b^m:ℕ):ℝ)) :
    ((selected N b m j H a).card:ℝ) * (((H:ℝ)/2)^Fintype.card I)^2 ≤
      (H:ℝ)^Fintype.card I*N + ((H:ℝ)^Fintype.card I)^2*(N/X^(1/1000:ℝ)) := by
  have hp := (Real.exp_pos _).trans_le hX
  have h := mean_square (fun u : I → Fin H => mode b m j a u)
    (fun _ _ => wave_norm _) (by positivity : 0 ≤ (N:ℝ)/X^(1/1000:ℝ))
    (fun _ _ hne => off_mode ha lo hi hb hh hN hj hm hX hu hx hx' hA hne)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
  apply le_trans _ h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show selected N b m j H a ⊆ range N from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity)
    (signal_product (fun i => (Nat.le_add_right _ _).trans (hi i)) (by omega)
      (mem_filter.mp hn).2) _

end Niceness.Audit.Many
