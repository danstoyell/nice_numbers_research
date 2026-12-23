import PairedSlopeOffset
import ProgressionAverage

/-! The exact orbit of the first pair of copies at all integer shifts. -/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
set_option maxRecDepth 8000

variable {j P A Q K U h : ℕ} [NeZero K] [NeZero Q] {X : ℝ}

def numerator (j x : ℕ) : ℤ := j*(x:ℤ)^(j-1)

omit [NeZero K] [NeZero Q] in
theorem Target.slope_eq (t : Target X P Q U j) (x : ℕ) :
    slope j P U 0 x = numerator j x/(Q:ℝ) := by
  have qp := t.qp
  have up := t.up
  rw [slope,numerator,t.product];push_cast;rw [add_zero];field_simp

theorem word (kind : j=2 ∨ j=3) (ap : 0<A) (place : A*K=P*Q)
    (qp : Q ∣ P) (f : ZMod K → ℂ) (x h : ℕ) (z : ℤ) :
    wordAG f (intercept j P Q K h x) (slopeAF Q (numerator j (x+h)) z) =
      f (windowAB A K (((x:ℤ)+P*z+h)^j)) := by
  have qp' := NeZero.pos Q
  let y := slopeAF Q (numerator j (x+h)) z
  have pp : 0<P := Nat.pos_of_mul_pos_right (place ▸ Nat.mul_pos ap (NeZero.pos K))
  have e : (Q:ℤ) ∣ (y.val:ℤ)-z*numerator j (x+h) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp [y,slopeAF]
  obtain ⟨p,hp⟩ := e
  have r : (y.val:ℝ)-z*(j*((x:ℝ)+h)^(j-1)) = Q*(p:ℝ) := by
    unfold numerator at hp;exact_mod_cast hp
  have v : (A:ℝ)*K=P*(Q:ℝ) := by exact_mod_cast place
  have t : (K:ℝ) = P*Q/(A:ℝ) := by rw [← v];field_simp
  have g : (y.val:ℝ)*K/Q + intercept j P Q K h x =
      (((((x:ℤ)+h)^j+j*((x:ℤ)+h)^(j-1)*P*z:ℤ):ℝ)/A)+((p*K:ℤ):ℝ) := by
    unfold intercept
    push_cast
    rw [show (y.val:ℝ) = z*(j*((x:ℝ)+h)^(j-1))+Q*p by linarith,t]
    field_simp
    ring
  have d : A*K∣P^2 := by rw [place,pow_two];exact mul_dvd_mul_left P qp
  rw [add_right_comm (x:ℤ),linearAB ap d _ _ _ kind,wordAG,g,Int.floor_add_intCast,
    Int.floor_div_natCast,Int.floor_intCast]
  simp [windowAB]

theorem pair (kind : j=2 ∨ j=3) (ap : 0<A) (place : A*K=P*Q)
    (qp : Q ∣ P) (qh : Q ∣ h) (f : ZMod K → ℂ) (x : ℕ) (z : ℤ) :
    twinsAG f (intercept j P Q K 0 x) (intercept j P Q K h x)
      (slopeAF Q (numerator j x) z) =
      f (windowAB A K (((x:ℤ)+P*z)^j)) * conj (f (windowAB A K (((x:ℤ)+P*z+h)^j))) := by
  have e : (numerator j (x+h):ZMod Q)=(numerator j x:ZMod Q) := by
    have hz : (h:ZMod Q)=0 := (ZMod.natCast_eq_zero_iff h Q).mpr qh
    simp [numerator,hz]
  have v := word kind ap place qp f x h z
  rw [show slopeAF Q (numerator j (x+h)) z = slopeAF Q (numerator j x) z by simp [slopeAF,e]] at v
  have u := word kind ap place qp f x 0 z
  simp only [add_zero,Nat.cast_zero] at u
  rw [twinsAG,v,u]

end Niceness.Audit.PairedSlope
