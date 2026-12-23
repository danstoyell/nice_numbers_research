import PairedSlopeSquare

/-! Uniform paired tests for both powers, including the other target row. -/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 16000

def slope (j P U : ℕ) (w : ℤ) (x : ℕ) : ℝ := j*(x+(w:ℝ))^(j-1)*U/P

def mixed (j l P U V : ℕ) (w a r : ℤ) (x : ℕ) :=
  a*slope j P U 0 x + r*slope l P V w x

variable {P Q U V j l : ℕ} {X : ℝ} {a r w : ℤ}

structure Target (X : ℝ) (P Q U j : ℕ) : Prop extends Scale X P Q U where
  kind : j=2 ∨ j=3
  short : j=2 → (Q:ℝ) ≤ X^904

theorem Target.only (h : Target X P Q U j) (m : Mode X a r)
    (alt : l=2 ∨ l=3) (vp : 0<V) (pv : V∣P ∨ P∣V)
    (dense : (P:ℝ) ≤ X^22*(Bad X P (mixed j l P U V w a r)).card) :
    j=l ∧ a*U+r*V=0 ∧ ¬ Apart X Q w := by
  have hp := h.toScale
  let f := mixed j l P U V w a r
  have sim (A B : ℤ) (c : ℝ)
      (e : ∀ i : ℕ, f i = quadratic (A/(P:ℝ)) (B/(P:ℝ)) c i) :=
    simultaneous (a:=A) (r:=B) (c:=c) h.large hp.length (S:=Bad X P f) (filter_subset _ _)
      (fun i hi => by rw [← e];exact (mem_filter.mp hi).2) dense
  rcases h.kind with rfl|rfl <;> rcases alt with rfl|rfl
  · obtain ⟨q,qp,qu,_,dv⟩ := sim 0 (2*(a*U+r*V)) (2*r*V*w/(P:ℝ))
      (by intro i;unfold f mixed slope quadratic;norm_num;ring)
    have eq := hp.joint m vp pv qp qu (by decide : 0<2) (by decide) (by exact_mod_cast dv)
    refine ⟨rfl,eq,?_⟩
    intro sep
    have cp : 0 < ((Bad X P (mixed 2 2 P U V w a r)).card:ℝ) :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hp.pp) dense) (pow_pos hp.xp _).le
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp cp)
    apply hp.square m (h.short rfl) sep
    have et : (r:ℝ)*V = -(a*(U:ℝ)) := by exact_mod_cast eq_neg_of_add_eq_zero_right eq
    have up := h.up
    have t : mixed 2 2 P U V w a r x = -(2*(a:ℝ)*w)/Q := by
      unfold mixed slope
      norm_num
      rw [h.product,Nat.cast_mul]
      have qp := hp.qp
      field_simp
      linear_combination ((x:ℝ)+w)*et
    rw [← t]
    exact (mem_filter.mp hx).2
  · obtain ⟨q,qp,qu,a₁,a₂⟩ := sim (3*(r*V)) (2*(a*U)+6*(r*V)*w) (3*r*V*(w:ℝ)^2/P)
      (by intro i;unfold f mixed slope quadratic;norm_num;ring)
    exfalso
    apply hp.lone m qp qu (by decide : 0<2) (by decide)
    convert dvd_sub a₂ (dvd_mul_of_dvd_left a₁ (2*w)) using 1
    push_cast
    ring
  · obtain ⟨q,qp,qu,dv,_⟩ := sim (3*(a*U)) (2*(r*V)) (2*r*V*w/(P:ℝ))
      (by intro i;unfold f mixed slope quadratic;norm_num;ring)
    exact False.elim (hp.lone m qp qu (by decide : 0<3) (by decide) (by exact_mod_cast dv))
  obtain ⟨q,qp,qu,dv,dx⟩ := sim (3*(a*U+r*V)) (6*(r*V)*w) (3*r*V*(w:ℝ)^2/P)
    (by intro i;unfold f mixed slope quadratic;norm_num;ring)
  have eq := hp.joint m vp pv qp qu (by decide : 0<3) (by decide) (by exact_mod_cast dv)
  exact ⟨rfl,eq,fun sep => hp.cross m sep qp qu eq dx⟩

end Niceness.Audit.PairedSlope
