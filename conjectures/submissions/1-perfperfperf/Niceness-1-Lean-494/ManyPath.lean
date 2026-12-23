import ProgressionSparse

/-! # Independent centered draws along a full shift path -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid

def pathAvg : List LawAE → (List ShiftAE → ℝ) → ℝ
  | [],g => g []
  | p::ps,g => p.avg fun u => pathAvg ps (fun l => g (u::l))

abbrev Path (n : ℕ) := Fin n → Bool

def pick (e : Bool) (u : ShiftAE) := if e then u.2 else u.1

def offset : {n : ℕ} → Path n → List ShiftAE → ℤ
  | 0,_,_ => 0
  | _+1,_,[] => 0
  | n+1,w,u::us => pick (w 0) u + offset (n := n) (fun i => w i.succ) us

@[simp] theorem offset_cons {n : ℕ} (w : Path (n+1)) (u : ShiftAE) (us : List ShiftAE) :
    offset w (u::us) = pick (w 0) u + offset (fun i : Fin n => w i.succ) us := rfl

@[simp] theorem offset_zero (w : Path 0) (us : List ShiftAE) : offset w us = 0 := rfl

@[simp] theorem offset_replicate {n : ℕ} (w : Path n) :
    offset w (List.replicate n (0,0)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,pick,ih]

end Niceness.Audit.Progression
