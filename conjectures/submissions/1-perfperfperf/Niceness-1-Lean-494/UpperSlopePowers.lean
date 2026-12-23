import UpperSlopeArc
import UpperSlopeTests

/-! Dyadic block geometry. -/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
noncomputable section

variable {X x y : ℝ} {P Q K W R T D : ℕ} {m d : ℤ}

def Dyadic (n : ℕ) : Prop := ∃ j : ℕ, n=2^j

theorem Dyadic.mul (p : Dyadic P) (q : Dyadic Q) : Dyadic (P*Q) := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  exact ⟨i+j,(pow_add _ _ _).symm⟩

theorem Dyadic.pow (p : Dyadic P) (n : ℕ) : Dyadic (P^n) := by
  obtain ⟨i,rfl⟩ := p
  exact ⟨i*n,(pow_mul _ _ _).symm⟩

theorem Dyadic.pos (p : Dyadic P) : 0 < P := by
  obtain ⟨i,rfl⟩ := p
  positivity

theorem Dyadic.dvd (p : Dyadic P) (q : Dyadic Q) (le : P ≤ Q) : P ∣ Q := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp le)

theorem Dyadic.comparable (p : Dyadic P) (q : Dyadic Q) : P ∣ Q ∨ Q ∣ P :=
  (le_total P Q).imp (p.dvd q) (q.dvd p)

/-- The broad dyadic margins used to control the intercept difference
follow from the narrower slope window. -/
theorem Window.retained (w : Window X P Q (R^20)) (xr : X ≤ R)
    (p : Dyadic P) (q : Dyadic Q) (r : Dyadic R)
    (mf : ¬ (R:ℤ) ∣ m) (df : ¬ (R:ℤ) ∣ d) : Retained R P Q m d := by
  have xp := w.xp
  have rr : 4 ≤ R := by exact_mod_cast (show (4:ℝ) ≤ R by linarith [w.large])
  have rp := r.pos
  have sq := pow_le_pow_left₀ xp.le xr 2
  refine ⟨rr,r,w.pp,w.qp,((p.pow 2).mul (r.pow 38)).dvd q ?_,?_,mf,df⟩
  · have a := w.lower.trans (mul_le_mul_of_nonneg_right sq (Nat.cast_nonneg _))
    push_cast at a
    have b : (P:ℝ)^2*R^38 ≤ Q := by
      apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ)^2 by positivity)
      linarith only [a]
    exact_mod_cast b
  have a := w.upper.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right sq (sq_nonneg _)) (sq_nonneg _))
  push_cast at a
  exact_mod_cast (show (Q:ℝ) ≤ (P:ℝ)^2*R^42 by linarith only [a])

theorem Nuisance.of_other (z : ℝ) : Nuisance P Q K W x (fun _ => z) := by
  simpa only [zero_mul,zero_add] using (Nuisance.affine (P:=P) (Q:=Q) (K:=K)
    (W:=W) (x:=x) 0 z)

theorem Nuisance.of_square (y : ℝ) (D : ℕ) :
    Nuisance P Q K W x (fun i => 2*(y+P*i)/D) := by
  have e : (fun i : ℕ => 2*(y+P*i)/D) = (fun i : ℕ => (2*(P:ℝ)/D)*i+2*y/D) := by
    funext i;ring
  rw [e]
  exact .affine _ _

theorem Nuisance.of_cube (p : Dyadic P) (q : Dyadic Q) (k : Dyadic K) (d : Dyadic D)
    (wp : 0 < W) (offset : y=x ∨ D ≤ P^2)
    (disjoint : D*K ≤ Q ∨ Q*W ≤ D) : Nuisance P Q K W x (cube P D y) := by
  refine .cubic D y d.pos ((p.pow 2).comparable d) offset ?_
  rcases disjoint with l|h
  · have v := (d.mul k).dvd q l
    exact .inl ⟨dvd_of_mul_right_dvd v,v⟩
  exact .inr ⟨q.dvd d ((Nat.le_mul_of_pos_right Q wp).trans h),h⟩

end
end Niceness.Audit.UpperSlope
