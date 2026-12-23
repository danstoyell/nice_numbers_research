import UpperSlopeArc
import AuxLinearWords

/-!
# The common Dirichlet multiplier and the cost of removing bad cells

There is one multiplier per cell, independent of the frequency. The
estimate on discarded cells counts left endpoints. Each frequency used
in the arc bound is an exact nonconstant character on the cell index.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight AuxNiceness.C3.Cost.Mid
open Niceness.C3 (turnZ turn_add turn_int twist_identity)
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {R W P M L A : ℕ} {m : ℕ → ℕ}

theorem character_zero (ap : 0<A) (al : A<L) :
    ∑ i ∈ range L, turnZ (i*((A:ℝ)/L)) = 0 := by
  have lp : 0<L := ap.trans al
  let x := (A:ℝ)/L
  have xp : 0<x := by unfold x;positivity
  have xu : x<1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast al)
  have ne : 1-turnZ x ≠ 0 := by
    have h := twist_identity (min_le_left x (1-x))
      (by linarith [min_le_right x (1-x)]) (lt_min xp (by linarith))
    intro z; rw [z] at h; norm_num at h
  apply (mul_eq_zero.mp (show (∑ i ∈ range L, turnZ (i*x))*(1-turnZ x)=0 from ?_)).resolve_right ne
  have t (i : ℕ) : turnZ (i*x)*(1-turnZ x) = turnZ (i*x)-turnZ (((i+1:ℕ):ℝ)*x) := by
    rw [mul_sub,mul_one,← turn_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rw [sum_mul]
  simp only [t,sum_range_sub']
  rw [show (L:ℝ)*x = ((A:ℤ):ℝ) by unfold x;push_cast;field_simp,turn_int]
  simp [turnZ]

theorem residues (ap : 0<A) (am : A*M<L) (mp : 0<M) :
    (((range L).filter fun a : ℕ => NearInteger (A*(a:ℝ)/L) (1/(M:ℝ))).card:ℝ) ≤
    512*L/(M:ℝ) := by
  have e : FourierCap L M (fun a => A*(a:ℝ)/L) := by
    intro j jp ju
    have z (i : ℕ) : j*(A*(i:ℝ)/L) = i*(((A*j:ℕ):ℝ)/L) := by push_cast;ring
    simp only [z]
    rw [character_zero (by positivity) ((Nat.mul_le_mul_left A ju).trans_lt am),norm_zero]
    positivity
  simpa only [arc,sub_zero] using arc_bound mp e 0

structure Selection (R W P : ℕ) (m : ℕ → ℕ) : Prop where
  pos : ∀ a, 1 ≤ m a
  cap : ∀ a, m a ≤ R^100
  approx : ∀ a, ∃ z : ℤ, |6*(m a:ℝ)*(W*a:ℕ)/P-z| ≤ 1/(R:ℝ)^100

theorem select (rp : 0 < R) (W P : ℕ) : ∃ m, Selection R W P m := by
  choose m mp mu h using fun a : ℕ =>
    dirichletAB (by positivity : 0<R^100) (6*((W*a:ℕ):ℝ)/P)
  refine ⟨m,mp,mu,?_⟩
  intro a
  obtain ⟨z,hz⟩ := h a
  refine ⟨z,?_⟩
  rw [Nat.cast_pow] at hz
  rw [show 6*(m a:ℝ)*(W*a:ℕ)/P = m a*(6*((W*a:ℕ):ℝ)/P) by ring]
  exact hz

def discarded (R : ℕ) (m : ℕ → ℕ) := (range (R^210)).filter fun a => R ∣ m a

end
end Niceness.Audit.UpperSlope
