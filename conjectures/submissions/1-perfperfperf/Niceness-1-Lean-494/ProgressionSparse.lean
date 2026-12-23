import ProgressionLaw

/-! # The sparse exponential sum after all directions have been taken -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid

def freq (R : ℕ) (α : ℝ) (a : ℤ) (F : ℤ → ℂ) :=
  ‖∑ z ∈ range R, AuxNiceness.C3.turnZ (a*α*z) * F z‖ / R

def atEnd (g : (ℤ → ℂ) → ℝ) : List LawAE → (ℤ → ℂ) → ℝ
  | [], f => g f
  | p :: ps, f => p.avg (fun u => atEnd g ps (pairAE u f))

def sparse (R : ℕ) (α : ℝ) (a : ℤ) := atEnd (freq R α a)

def modes (J : ℕ) := (Finset.Ioc (-(J:ℤ)) (J:ℤ)).erase 0

def total (R J : ℕ) (α : ℝ) (ps : List LawAE) (f : ℤ → ℂ) :=
  ∑ a ∈ modes J, sparse R α a ps f

end Niceness.Audit.Progression
