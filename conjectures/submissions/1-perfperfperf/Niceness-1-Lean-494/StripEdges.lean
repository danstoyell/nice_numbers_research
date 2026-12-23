import StripTaylor

/-! # Integrated boundary mass for linear windows on a strip -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset AuxNiceness.C3.Cost.Mid Progression
open scoped Classical

variable {N P R : ℕ} {τ : ℝ}

def windows (l : List Block) (P x : ℕ) := l.map fun w => w.win P x

def value (l : List Block) (n : ℤ) := (l.map fun w => w.digit n).prod

theorem one_cut {w : Block} (h : w.Valid N P R) (ps : P*R ≤ N)
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/256) :
    ∑ x ∈ range N, ((cutsAD (w.win P x) τ R 0).card:ℝ) ≤ (N:ℝ)*(2048*τ*R) := by
  have tp := le_trans (by positivity : (0:ℝ) ≤ 1/R) ht
  simp only [cutsAD,←sum_boole,Int.add_zero,Int.cast_natCast]
  rw [sum_comm]
  apply le_trans (b:=∑ _z ∈ range R, 1024*(2*τ)*N) _ (by simp only [sum_const,card_range,nsmul_eq_mul]; exact le_of_eq (by ring))
  apply sum_le_sum
  intro z hz
  apply le_trans _ (h.place.edge (τ:=2*τ) (by linarith) (by linarith) (P*z))
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Block.edge h ps (mem_range.mp hx) (mem_range.mp hz) ht he⟩

theorem all_cuts (l : List Block) (h : ∀ w ∈ l, w.Valid N P R) (ps : P*R ≤ N)
    (ht : 1/(R:ℝ) ≤ τ) (hu : τ ≤ 1/256) :
    ∑ x ∈ range N, Upper.cuts R τ (windows l P x) ≤
      (N:ℝ)*(l.length*(2048*τ*R)) := by
  induction l with
  | nil => simp [Upper.cuts,windows]
  | cons a l ih =>
    have e := one_cut (h a (by simp)) ps ht hu
    have g := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [Upper.cuts,windows,List.map_cons,List.sum_cons,sum_add_distrib,List.length_cons] at g ⊢
    exact (add_le_add e g).trans_eq (by push_cast;ring)

end Niceness.Audit.Strip
