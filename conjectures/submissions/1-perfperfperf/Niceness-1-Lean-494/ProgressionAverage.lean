import ProgressionSparse

/-! # The error and the main term under further directions -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate Classical

variable {R J M : ℕ} [NeZero M] {α : ℝ}

theorem atEnd_nonneg {g : (ℤ → ℂ) → ℝ} (h : ∀ f, 0 ≤ g f) (ps : List LawAE)
    (f : ℤ → ℂ) : 0 ≤ atEnd g ps f := by
  induction ps generalizing f with
  | nil => exact h _
  | cons p ps ih =>
    rw [atEnd,← p.const 0]
    exact p.mono fun _ _ _ _ => ih _

theorem total_nonneg (R J : ℕ) (α : ℝ) (ps : List LawAE) (f : ℤ → ℂ) :
    0 ≤ total R J α ps f :=
  sum_nonneg (fun _ _ => atEnd_nonneg (g:=freq R α _) (by intro;unfold freq;positivity) _ _)

theorem total_step (p : LawAE) (ps : List LawAE) (f : ℤ → ℂ) :
    total R J α (p::ps) f = p.avg fun u => total R J α ps (pairAE u f) := by
  simpa only [total,sparse,atEnd,one_mul] using
    (p.sum (modes J) (fun _ => 1) fun a u => sparse R α a ps (pairAE u f)).symm

theorem avg_mul (p : LawAE) (c : ℝ) (f : ShiftAE → ℝ) :
    p.avg (fun u => c * f u) = c * p.avg f := by
  unfold LawAE.avg
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def orbit (x : ℤ →+ ZMod M) (F : ℤ → ℂ) (A : ZMod M → ℂ) (s : ZMod M)
    (z : ℤ) := A (x z+s)*F z

def center (x : ℤ →+ ZMod M) : List LawAE → (ZMod M → ℂ) → ℝ
  | [], A => ‖meanAE A‖
  | p :: ps, A => p.avg fun u => center x ps (diffAE (incAE x u) A)

omit [NeZero M] in
theorem orbit_pair (x : ℤ →+ ZMod M) (F : ℤ → ℂ) (A : ZMod M → ℂ) (s : ZMod M)
    (u : ShiftAE) : pairAE u (orbit x F A s) =
      orbit x (pairAE u F) (diffAE (incAE x u) A) (x u.1+s) := by
  funext z
  simp only [pairAE,orbit,diffAE,incAE,map_mul,map_add,add_assoc]
  rw [show x u.1+(s+(x u.2-x u.1)) = x u.2+s by abel]
  ring

end Niceness.Audit.Progression
