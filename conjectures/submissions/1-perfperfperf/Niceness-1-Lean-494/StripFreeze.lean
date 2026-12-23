import StripMean

/-! # Replacing a complete root sum by translated rows -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {N P R : ℕ} {U Z : ℕ → ℂ} {G : ℤ → ℂ}

theorem variation (N h : ℕ) (hz : ∀ n, ‖Z n‖ ≤ 1) :
    ∑ x ∈ range N, ‖extendY N Z (x+h)-extendY N Z x‖ ≤
      2*h*((jumpsY N Z).card:ℝ) := by
  let A := extendY N Z
  let g := fun i => ‖A (i+1)-A i‖
  have bound : ∑ i ∈ range (N+h), g i ≤ 2*((jumpsY (N+h) A).card:ℝ) := by
    rw [jumpsY,mul_comm,←nsmul_eq_mul,←sum_const,sum_filter]
    apply sum_le_sum
    intro i _
    split
    · have h1 : ‖A (i+1)‖ ≤ 1 := hz _
      have h2 : ‖A i‖ ≤ 1 := hz _
      exact (norm_sub_le _ _).trans (by linarith)
    · rename_i e
      simp [g,not_ne_iff.mp e]
  have cut : (jumpsY (N+h) A).card ≤ (jumpsY N Z).card := by
    apply (countY N _ _).trans
    exact card_le_card (filter_subset_filter _ (range_mono (Nat.sub_le N 1)))
  have one (i : ℕ) (hi : i ∈ range h) :
      ∑ x ∈ range N, g (x+i) ≤ 2*((jumpsY N Z).card:ℝ) := by
    have e : ∑ x ∈ range N, g (x+i) ≤ ∑ u ∈ range (i+N), g u := by
      rw [sum_range_add]
      simp only [add_comm _ i]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)
    apply e.trans
    apply (sum_le_sum_of_subset_of_nonneg (f:=g) (range_mono (by have := mem_range.mp hi; omega :
      i+N ≤ N+h)) (fun _ _ _ => norm_nonneg _)).trans
    exact bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cut) (by norm_num))
  have a := sum_le_sum one
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at a
  apply le_trans _ (a.trans_eq (by ring))
  apply sum_le_sum
  intro x _
  have e := norm_sum_le (range h) (fun i => A (x+(i+1))-A (x+i))
  rw [sum_range_sub (fun i => A (x+i)),add_zero] at e
  simpa only [←add_assoc] using e

def raw (P N : ℕ) (U Z : ℕ → ℂ) (G : ℤ → ℂ) :=
  ∑ n ∈ range N, U (n%P) * (Z n * G n)

theorem shift (P N z : ℕ) (hu : ∀ n, ‖U n‖ ≤ 1) (hz : ∀ n, ‖Z n‖ ≤ 1)
    (hg : unitAE G) :
    ‖raw P N U Z G - ∑ x ∈ range N, U (x%P) * (extendY N Z x * G (x+P*(z:ℤ)))‖ ≤
      2*((P*z:ℕ):ℝ)*(1+(jumpsY N Z).card) := by
  let A := extendY N Z
  let F := fun n : ℤ => U (n.toNat%P) * (A n.toNat * G n)
  have hF : unitAE F := by
    intro n
    simp only [F, A, extendY, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hu _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (hg _))
  have eq : raw P N U Z G = ∑ x ∈ range N, F x := by
    apply sum_congr rfl
    intro i hi
    have e : i ≤ N-1 := by have := mem_range.mp hi; omega
    simp [F,A,extendY,min_eq_left e]
  have gap := shift_posAD F hF N (P*z)
  rw [eq,mul_add,mul_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ range N, F (i+((P*z:ℕ):ℤ))) _).trans
  refine add_le_add gap ?_
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (variation N (P*z) hz)
  apply sum_le_sum
  intro x _
  simp only [F,A,←Int.natCast_add,Int.toNat_natCast,Nat.add_mul_mod_self_left]
  rw [Int.natCast_add,Nat.cast_mul,←mul_sub,←sub_mul,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hu _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hg _))

theorem freeze {δ : ℝ} (rp : 0 < R) (hu : ∀ n, ‖U n‖ ≤ 1) (hz : ∀ n, ‖Z n‖ ≤ 1)
    (hg : unitAE G) (h : ∑ x ∈ range N, rows P R x G ≤ N*R*δ) :
    ‖raw P N U Z G‖ ≤ 2*P*R*(1+(jumpsY N Z).card) + N*δ := by
  let A := fun x => U (x%P) * extendY N Z x
  let g := fun z : ℕ => ∑ x ∈ range N, A x * G (x+P*(z:ℤ))
  have first : ‖∑ z ∈ range R, (raw P N U Z G - g z)‖ ≤
      R*(2*P*R*(1+((jumpsY N Z).card:ℝ))) := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _z ∈ range R, 2*P*R*(1+((jumpsY N Z).card:ℝ))) _ (by simp)
    apply sum_le_sum
    intro z hz'
    have e := shift P N z hu hz hg
    rw [Nat.cast_mul,←mul_assoc] at e
    apply le_trans _ (e.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (mem_range.mp hz').le) (by positivity)) (by positivity)))
    simp only [g,A,mul_assoc,le_refl]
  have second : ‖∑ z ∈ range R, g z‖ ≤ N*R*δ := by
    unfold g
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    apply le_trans _ h
    apply sum_le_sum
    intro x _
    rw [←mul_sum,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [show A x = U (x%P) * extendY N Z x from rfl,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hz _))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at first
  have a := (norm_le_norm_sub_add _ _).trans (add_le_add first second)
  rw [norm_mul,Complex.norm_natCast] at a
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<R)
  exact a.trans_eq (by ring)

end Niceness.Audit.Strip
