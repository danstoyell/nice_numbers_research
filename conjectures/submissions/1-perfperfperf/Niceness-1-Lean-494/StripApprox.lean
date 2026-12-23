import StripEdges
import StripTarget

/-! # Replacing all linear blocks simultaneously before any shifts -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Progression
open scoped Classical

variable {N P R x : ℕ} {τ : ℝ}

theorem value_cap (l : List Block) (n : ℤ) : ‖value l n‖ ≤ 1 := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    change ‖a.digit n * value l n‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a.cap _)).trans ih

theorem one_approx {w : Block} (h : w.Valid N P R) (ps : P*R ≤ N)
    (ht : 1/(R:ℝ) ≤ τ) (hx : x < N) :
    ∑ z ∈ range R, ‖w.digit (x+P*(z:ℤ)) - (w.win P x).val z‖ ≤
      2*((cutsAD (w.win P x) τ R 0).card:ℝ) := by
  rw [mul_comm,←nsmul_eq_mul,←sum_const,cutsAD,sum_filter]
  apply sum_le_sum
  intro z hz
  split
  · exact (norm_sub_le _ _).trans (by
      exact (add_le_add (w.cap _) (w.cap _)).trans (by norm_num))
  · rename_i e
    have he : ¬ edgeAD τ (w.linear P x z) := by simpa [Block.linear] using e
    rw [Block.stable h ps hx (mem_range.mp hz) ht he,sub_self,norm_zero]

theorem approx (l : List Block) (h : ∀ w ∈ l, w.Valid N P R) (ps : P*R ≤ N)
    (ht : 1/(R:ℝ) ≤ τ) (hx : x < N) :
    ∑ z ∈ range R, ‖value l (x+P*(z:ℤ)) - Upper.nuisance (windows l P x) z‖ ≤
      2*Upper.cuts R τ (windows l P x) := by
  induction l with
  | nil => simp [value,windows,Upper.nuisance,Upper.cuts]
  | cons w l ih =>
    have a := one_approx (h w (by simp)) ps ht hx
    have b := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change _ ≤ 2*(((cutsAD (w.win P x) τ R 0).card:ℝ)+Upper.cuts R τ (windows l P x))
    rw [mul_add]
    apply le_trans _ (add_le_add a b)
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro z _
    let A := w.digit (x+P*(z:ℤ))
    let B := value l (x+P*(z:ℤ))
    let C := (w.win P x).val z
    let D := Upper.nuisance (windows l P x) z
    change ‖A*B-C*D‖ ≤ ‖A-C‖+‖B-D‖
    rw [show A*B-C*D = (A-C)*B+C*(B-D) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (value_cap _ _))
      (mul_le_of_le_one_left (norm_nonneg _) (w.cap _))

end Niceness.Audit.Strip
