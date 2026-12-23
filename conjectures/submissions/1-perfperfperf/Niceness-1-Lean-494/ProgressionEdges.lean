import ProgressionPower
import UpperFees

/-! # Returning every nuisance cut to the full root interval -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {P R : ℕ} {τ : ℝ}

theorem place_sum (P R : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (P*R), f i = ∑ z ∈ range R, ∑ x ∈ range P, f (P*z+x) := by
  induction R with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]

theorem one_cut (a : BlockAH P) (h : Place R P a.band.start a.band.degree)
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128) :
    ∑ x ∈ range P, ((cutsAD (a.win x) τ R 0).card:ℝ) ≤ (P:ℝ)*(1024*τ*R) := by
  let f := fun i : ℕ => ((i:ℝ)+a.offset)^a.band.degree / a.band.start
  have he := edge (K:=P*R) (f:=f) h.rp ht hu (fun d dp du => h.shifted dp du a.offset)
  apply le_trans _ (he.trans_eq (by push_cast;ring))
  have ec : ((edgeSet (P*R) τ f).card:ℝ) =
      ∑ i ∈ range (P*R), if edgeAD τ (f i) then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [ec,place_sum P R,sum_comm]
  apply sum_le_sum
  intro x _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hm,hz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hm,?_⟩
  have v := edge_moveAH (τ:=τ) a 1 0 x z (by simpa [rootAH] using hz)
  have eq : digitAC 1 a.band.start a.band.degree ((0:ℕ)+a.offset+P*z:ℝ) 0 x =
      f (P*z+x) := by
    unfold f digitAC
    push_cast
    ring
  rw [←eq]
  exact v

theorem all_cuts (l : List (BlockAH P)) (h : ∀ a ∈ l, Place R P a.band.start a.band.degree)
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/128) :
    ∑ x ∈ range P, Upper.cuts R τ (l.map fun a => a.win x) ≤
      (P:ℝ)*(l.length*(1024*τ*R)) := by
  induction l with
  | nil => simp [Upper.cuts]
  | cons a l ih =>
    have e := one_cut a (h a (by simp)) ht hu
    have g := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [Upper.cuts,List.map_cons,List.sum_cons,sum_add_distrib,List.length_cons] at g ⊢
    exact (add_le_add e g).trans_eq (by push_cast;ring)

theorem cuts_nonneg (R : ℕ) (τ : ℝ) (l : List WindowAD) :
    0 ≤ Upper.cuts R τ l := by
  induction l with
  | nil => simp [Upper.cuts]
  | cons a l ih => exact add_nonneg (Nat.cast_nonneg _) ih

end Niceness.Audit.Progression
