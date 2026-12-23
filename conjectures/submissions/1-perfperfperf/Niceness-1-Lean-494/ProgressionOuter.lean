import AuxIteration
import PairedFourth

/-! # Restoring the full d,v,x ranges after deleting short and exceptional rows -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Paired AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {P Q R S Y V : ℕ} {Z : ℤ → ℂ} {η ξ : ℝ}

theorem line_unit (hz : unitAE Z) (h v x : ℕ) : line P R h v x Z ≤ R := by
  have h1 (x : ℤ) : ‖Z x * star (Z (x+h))‖ ≤ 1 := by
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (hz _)
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _z ∈ range R, (1:ℝ)) _ (by simp)
  apply sum_le_sum
  intro z _
  rw [fourAB,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h1 _)).trans (h1 _)

theorem restore (hz : unitAE Z) {h v : ℕ} {A : Finset ℕ}
    (ha : A ⊆ range P) (bad : ((range P \ A).card:ℝ) ≤ P*ξ)
    (good : ∑ x ∈ A, line P R h v x Z ≤ P*R*(2*η)) :
    ∑ x ∈ range P, line P R h v x Z ≤ P*R*(2*η+ξ) := by
  rw [←sum_sdiff ha]
  have c := sum_le_sum (s:=range P \ A) fun x _ => line_unit (P:=P) (R:=R) hz h v x
  rw [sum_const,nsmul_eq_mul] at c
  exact (add_le_add (c.trans (mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg _)))
    good).trans_eq (by ring)

theorem trim {S T : ℕ} {a b : ℝ} {f : ℕ → ℝ}
    (gp : 0 ≤ a) (bp : 0 ≤ b) (cap : ∀ i ∈ range S, f i ≤ b)
    (good : ∀ i ∈ range S, T ≤ i → f i ≤ a) :
    ∑ i ∈ range S, f i ≤ S*a+T*b := by
  rw [←sum_filter_add_sum_filter_not (range S) (fun i => T ≤ i)]
  apply add_le_add
  · apply (sum_le_sum fun i hi => good i (mem_filter.mp hi).1 (mem_filter.mp hi).2).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_filter_le _ _).trans (card_range _).le)) gp
  · apply (sum_le_sum fun i hi => cap i (mem_filter.mp hi).1).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ bp
    exact Nat.cast_le.mpr ((card_le_card (show (range S).filter (fun i => ¬T ≤ i) ⊆ range T
      from fun i hi => mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2))).trans (card_range _).le)

theorem outer (hz : unitAE Z) (sp : 0 < S) (yp : 0 < Y)
    (hp : 0 ≤ η) (xp : 0 ≤ ξ)
    (bound : ∀ d ∈ range S, 0 < d → ∀ v ∈ range Y, V ≤ v →
      ∃ A : Finset ℕ, A ⊆ range P ∧ ((range P \ A).card:ℝ) ≤ P*ξ ∧
        ∑ x ∈ A, line P R (Q*d) v x Z ≤ P*R*(2*η)) :
    meanBound P Q R S Y Z (2*η+ξ+V/Y+1/S) := by
  have cap (d v : ℕ) :
      ∑ x ∈ range P, line P R (Q*d) v x Z ≤ (P:ℝ)*R := by
    simpa using sum_le_sum (s:=range P) fun x _ => line_unit (P:=P) (R:=R) hz (Q*d) v x
  have kept (d) (hd : d ∈ range S) (dp : 0 < d) :
      (∑ v ∈ range Y, ∑ x ∈ range P, line P R (Q*d) v x Z) ≤
        Y*(P*R*(2*η+ξ)) + V*(P*R:ℝ) := by
    apply trim (by positivity) (by positivity) (fun v _ => cap d v)
    intro v hv hv'
    obtain ⟨A,hA,bad,good⟩ := bound d hd dp v hv hv'
    exact restore hz hA bad good
  have all (d : ℕ) (_ : d ∈ range S) :
      (∑ v ∈ range Y, ∑ x ∈ range P, line P R (Q*d) v x Z) ≤ Y*(P*R:ℝ) := by
    simpa using sum_le_sum (s:=range Y) fun v _ => cap d v
  unfold meanBound
  apply (trim (T:=1) (by positivity) (by positivity) all kept).trans_eq
  field_simp
  ring

end Niceness.Audit.Progression
