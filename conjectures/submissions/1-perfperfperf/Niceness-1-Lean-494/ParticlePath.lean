import ManyPath

/-! Explicit binary vertices for a list of differencing directions. -/
noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

def flip (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id _
def parity : {n : ℕ} → Path n → Bool
  | 0,_ => false
  | n+1,w => xor (w 0) (parity (n := n) (fun i => w i.succ))

@[simp] theorem flip_norm (b : Bool) (x : ℂ) : ‖flip b x‖ = ‖x‖ := by
  cases b <;> simp [flip]

theorem flip_xor (b c : Bool) (x : ℂ) :
    flip (xor b c) x = flip c (flip b x) := by
  cases b <;> cases c <;> simp [flip]

def points (n : ℕ) (us : List ShiftAE) (F : ℤ → ℂ) (z : ℤ) :=
  ∏ w : Path n, flip (parity w) (F (z + offset w us))

theorem points_cons (n : ℕ) (us : List ShiftAE) (F : ℤ → ℂ) (u : ShiftAE) :
    points (n+1) (u::us) F = points n us (pairAE u F) := by
  funext z
  unfold points
  rw [← Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.prod_prod_type,Fintype.prod_bool,mul_comm,← prod_mul_distrib]
  apply prod_congr rfl
  intro w _
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,parity,offset_cons,Fin.cons_zero,Fin.cons_succ,
    pick,ite_true,Bool.false_eq_true,ite_false,flip_xor,pairAE,map_mul]
  rw [show z+(u.1+offset w us) = z+offset w us+u.1 by ring,
    show z+(u.2+offset w us) = z+offset w us+u.2 by ring] <;> rfl

theorem at_points (ps : List LawAE) (F : ℤ → ℂ) (g : (ℤ → ℂ) → ℝ) :
    atEnd g ps F = pathAvg ps (fun us => g (points ps.length us F)) := by
  induction ps generalizing F with
  | nil =>
    have e : points 0 [] F = F := by
      funext z
      simp [points,parity,flip]
    simp only [atEnd,pathAvg,List.length_nil,e]
  | cons p ps ih =>
    simp only [atEnd,pathAvg,List.length_cons,points_cons,ih]

end Niceness.Audit.Particle
