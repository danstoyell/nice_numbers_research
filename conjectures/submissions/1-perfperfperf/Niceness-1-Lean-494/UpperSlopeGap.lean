import UpperSlopeDetect

/-!
# Arithmetic of nested place values

An integer p extremely close to a target plus a nuisance would give a
tiny nonzero distance between p and the nuisance alone. The latter's
numerator is too small for it to wrap around the circle. Thus p = 0,
where divisibility of the two place values supplies a uniform gap.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
noncomputable section
set_option maxRecDepth 4000

theorem integer_bound {z : ℤ} (hz : (z:ℝ) ≠ 0) : 1 ≤ |(z:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |z| by
    have : 0 < |z| := abs_pos.mpr (by exact_mod_cast hz)
    omega)

theorem tiny_integer {z : ℤ} (hz : |(z:ℝ)| < 1) : (z:ℝ) = 0 := by
  by_contra e
  exact hz.not_ge (integer_bound e)

theorem no_wrap {D B : ℕ} {p w : ℤ} (bd : B ∣ D ∨ D ∣ B)
    (bp : 0 < B) (dp : 0 < D) (h : (w:ℝ)*B/D - p ≠ 0)
    (small : (1+|(w:ℝ)|)*|(w:ℝ)*B/D - p| < 1) : (p:ℝ) = 0 := by
  apply tiny_integer
  rcases bd with bd|bd
  · obtain ⟨m,hm⟩ := bd
    have mp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ dp : 0 < B*m)
    have eq : (w:ℝ)*B/D = w/(m:ℝ) := by rw [hm,Nat.cast_mul]; field_simp
    rw [eq] at h small
    have e : (w/(m:ℝ)-p)*m = ((w-p*m:ℤ):ℝ) := by push_cast; field_simp
    have z := integer_bound (z:=w-p*m) (e ▸ mul_ne_zero h (by positivity))
    rw [← e,abs_mul,Nat.abs_cast] at z
    have f : |w/(m:ℝ)| ≤ |(w:ℝ)| * |w/(m:ℝ)-p| := by
      rw [abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),mul_assoc]
      exact le_mul_of_one_le_right (abs_nonneg _) z
    have g := abs_sub (w/(m:ℝ)) (w/(m:ℝ)-p)
    rw [sub_sub_cancel] at g
    linarith only [small,g,f]
  obtain ⟨m,hm⟩ := bd
  have e : (w:ℝ)*B/D - p = ((w*m-p:ℤ):ℝ) := by rw [hm]; push_cast; field_simp
  have t := integer_bound (z:=w*m-p) (e ▸ h)
  rw [← e] at t
  exact False.elim (small.not_ge (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (abs_nonneg _)) t))

theorem ratio_gap {Q D : ℕ} {a s : ℤ} {Y : ℝ} (qd : Q ∣ D ∨ D ∣ Q)
    (qp : 0 < Q) (dp : 0 < D) (ha : |(a:ℝ)| ≤ Y) (hs : |(s:ℝ)| ≤ Y)
    (ne : (a:ℝ)/Q + s/D ≠ 0) :
    |(a:ℝ)/Q| ≤ (1+Y)*|(a:ℝ)/Q + s/D| := by
  have yp := (abs_nonneg _).trans hs
  rcases qd with qd|qd
  · obtain ⟨m,hm⟩ := qd
    have e : ((a:ℝ)/Q + s/D)*D = ((a*m+s:ℤ):ℝ) := by
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      rw [hm]; push_cast; field_simp
    have t := integer_bound (z:=a*m+s) (e ▸ mul_ne_zero ne (by positivity))
    rw [← e,abs_mul,Nat.abs_cast] at t
    apply le_of_mul_le_mul_right _ (show 0 < (D:ℝ) by positivity)
    rw [mul_assoc (1+Y)]
    have z := mul_le_mul_of_nonneg_left t yp
    have u := abs_sub (((a:ℝ)/Q+s/D)*D) (s:ℝ)
    rw [show ((a:ℝ)/Q+s/D)*D-s = (a:ℝ)/Q*D by
      rw [add_mul,div_mul_cancel₀ _ (by positivity),add_sub_cancel_right],
      abs_mul,abs_mul,Nat.abs_cast] at u
    linarith only [z,u,hs]
  obtain ⟨m,hm⟩ := qd
  have e : ((a:ℝ)/Q+s/D)*Q = ((a+s*m:ℤ):ℝ) := by
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    rw [hm]; push_cast; field_simp
  have t := integer_bound (z:=a+s*m) (e ▸ mul_ne_zero ne (by positivity))
  rw [← e,abs_mul,Nat.abs_cast] at t
  rw [abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),mul_assoc]
  exact (ha.trans (le_add_of_nonneg_left (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) t)

end
end Niceness.Audit.UpperSlope
