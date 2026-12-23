import UpperSlopeDelta

/-!
# Sharp intercept arc counts

Square a short trigonometric sum that is large on an arc. There is no
boundary error and no choice of phase offset in the final bound.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open Niceness.C3 (turnZ turn_norm turn_int turn_neg turn_add turn_lip)
open scoped Classical
noncomputable section

variable {T K L R P Q : ℕ} {m d : ℤ} {f : ℕ → ℝ}

def arc (T K : ℕ) (f : ℕ → ℝ) (y : ℝ) :=
  (range T).filter fun i => NearInteger (f i-y) (1/(K:ℝ))

def peak (L : ℕ) (x : ℝ) := ∑ j ∈ range L, turnZ (j*x)

theorem peak_lower (kp : 0 < K) (lk : 32*L ≤ K) {x : ℝ}
    (h : NearInteger x (1/(K:ℝ))) : (L:ℝ)/2 ≤ ‖peak L x‖ := by
  obtain ⟨p,hp⟩ := h
  have e : ‖(L:ℂ)-peak L x‖ ≤ (L:ℝ)*(1/2) := by
    have c : (L:ℂ) = ∑ _ ∈ range L, (1:ℂ) := by simp
    rw [c,peak,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul,← card_range L,← sum_const,card_range]
    apply sum_le_sum
    intro j hj
    rw [norm_sub_rev,← turn_int (j*p)]
    apply (turn_lip _ _).trans
    rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,Nat.abs_cast]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
      (Nat.cast_nonneg (α:=ℝ) j)) (by norm_num : (0:ℝ) ≤ 16)).trans
    have v : 32*(j:ℝ) ≤ K := by exact_mod_cast
      (Nat.mul_le_mul_left 32 (mem_range.mp hj).le).trans lk
    field_simp
    linarith
  have v := norm_le_norm_sub_add (L:ℂ) (peak L x)
  rw [Complex.norm_natCast] at v
  linarith

def FourierCap (T K : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ K →
    ‖∑ n ∈ range T, turnZ (j*f n)‖ ≤ T/(K:ℝ)

theorem peak_upper (cap : FourierCap T K f) (lk : L ≤ K) (y : ℝ) :
    (∑ n ∈ range T, ‖peak L (f n-y)‖^2) ≤ 2*L*(T:ℝ) := by
  let F := fun i j n : ℕ => turnZ (i*(f n-y)-j*(f n-y))
  have pos (i j : ℕ) (h : j < i) (hi : i < L) :
      ‖∑ n ∈ range T, F i j n‖ ≤ T/(K:ℝ) := by
    have e (n : ℕ) : F i j n = turnZ (-((i-j:ℕ):ℝ)*y) * turnZ (((i-j:ℕ):ℝ)*f n) := by
      unfold F; rw [← turn_add,Nat.cast_sub h.le];congr 1;ring
    simp only [e,← mul_sum,norm_mul,turn_norm,one_mul]
    exact cap _ (by omega) (by omega)
  have bound (i : ℕ) (hi : i ∈ range L) (j : ℕ) (hj : j ∈ range L) :
      ‖∑ n ∈ range T, F i j n‖ ≤ (if i=j then (T:ℝ) else 0) + T/(K:ℝ) := by
    split_ifs with he
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact segment_unit (f:=F i j) (by simp [F,turn_norm]) T
    rw [zero_add]
    rcases lt_or_gt_of_ne he with h|h
    · have e (n : ℕ) : F i j n = (starRingEnd ℂ) (F j i n) := by
        unfold F; rw [← turn_neg,neg_sub]
      simp only [e,← map_sum,Complex.norm_conj]
      exact pos j i h (mem_range.mp hj)
    exact pos i j h (mem_range.mp hi)
  have e : ((∑ n ∈ range T, ‖peak L (f n-y)‖^2 : ℝ) : ℂ) =
      ∑ j ∈ range L, ∑ i ∈ range L, ∑ n ∈ range T, F i j n := by
    simp only [peak,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,mul_sum,sum_mul,
      F,sub_eq_add_neg,turn_add,turn_neg]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have t := congrArg norm e
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at t
  rw [t]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _j ∈ range L, 2*(T:ℝ))
  · apply sum_le_sum
    intro j hj
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=range L) (fun i hi => bound i hi j hj)).trans
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hj,sum_const,card_range,nsmul_eq_mul]
    have kp : 0 < K := by have := mem_range.mp hj; omega
    have u : L*(T/(K:ℝ)) ≤ T := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (T:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lk) (by positivity)
    linarith
  rw [sum_const,card_range,nsmul_eq_mul]; exact le_of_eq (by ring)

theorem arc_bound (kp : 0 < K) (cap : FourierCap T K f) (y : ℝ) :
    ((arc T K f y).card:ℝ) ≤ 512*T/(K:ℝ) := by
  by_cases kl : K < 32
  · have t : ((arc T K f y).card:ℝ) ≤ T :=
      Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
    apply t.trans
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ 512)) (by positivity)
  let L := K/32
  have lp : 0 < (L:ℝ) := by exact_mod_cast (by unfold L; omega : 0<L)
  have b : (K:ℝ) ≤ 64*L := by exact_mod_cast (by unfold L;omega : K ≤ 64*L)
  have u : ((arc T K f y).card:ℝ) * ((L:ℝ)/2)^2 ≤ 2*L*(T:ℝ) := by
    apply le_trans _ (peak_upper (L:=L) cap (by unfold L;omega) y)
    rw [← nsmul_eq_mul,← sum_const]
    have sb : arc T K f y ⊆ range T := filter_subset _ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sb
      (fun n _ _ => sq_nonneg _))
    apply sum_le_sum
    exact fun n hn => pow_le_pow_left₀ (by positivity)
      (peak_lower kp (by unfold L;omega) (mem_filter.mp hn).2) 2
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
  linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_right b (show 0 ≤ (L:ℝ)*T by positivity)]

theorem Retained.arc_bound (h : Retained R P Q m d) (kp : 0 < K) (ku : K^4 ≤ R) (x y : ℝ) :
    ((arc (R^20) K (delta R P Q m d x) y).card:ℝ) ≤ 512*((R^20:ℕ):ℝ)/(K:ℝ) := by
  by_cases k : 100 ≤ K
  · apply UpperSlope.arc_bound kp _ y
    intro j jp ju
    have rp : 0 < R := by linarith [h.large]
    exact h.mode (by exact_mod_cast k) (by exact_mod_cast ku) jp
      (ju.trans (((Nat.le_self_pow (by decide : 4 ≠ (0:ℕ)) _).trans ku).trans
        (Nat.le_self_pow (by decide) _)))
  apply le_trans (Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range _)))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ 512)) (by positivity)

end
end Niceness.Audit.UpperSlope
