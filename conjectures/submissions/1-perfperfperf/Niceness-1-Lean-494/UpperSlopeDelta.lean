import WeylQuadratic

/-!
# The difference of intercepts on the first target slope

Apply the proved quadratic inverse estimate to each Fourier mode.
The two exclusions on m,d rule out a small denominator after removal
of P² R^23. The estimates are independent of the base point x.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open Niceness.C3 (turnZ turn_norm dyadic_three)
noncomputable section
set_option maxRecDepth 4000

structure Retained (R P Q : ℕ) (m d : ℤ) : Prop where
  large : 4 ≤ R
  dyadic : ∃ e : ℕ, R = 2^e
  pp : 0 < P
  qp : 0 < Q
  low : P^2*R^38 ∣ Q
  high : Q ≤ P^2*R^42
  mfree : ¬ (R:ℤ) ∣ m
  dfree : ¬ (R:ℤ) ∣ d

def delta (R P Q : ℕ) (m d : ℤ) (x : ℝ) (i : ℕ) : ℝ :=
  ((x+P*i+(R:ℝ)^23*m*d)^3-(x+P*i)^3)/Q

variable {R P Q j : ℕ} {m d : ℤ} {Y : ℝ}

theorem Retained.factor (h : Retained R P Q m d) :
    ∃ G : ℕ, Q = P^2*R^23*G ∧ R^15 ∣ G ∧ G ≤ R^19 ∧ 0 < G := by
  have pp := h.pp
  have qp := h.qp
  have rp : 0 < R := by linarith [h.large]
  obtain ⟨g,hg⟩ := h.low
  have eq : Q = P^2*R^23*(R^15*g) := by rw [hg]; ring
  refine ⟨_,eq,dvd_mul_right _ _,?_,Nat.pos_of_mul_pos_left (eq ▸ qp)⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<P^2*R^23)
  rw [← eq]
  exact h.high.trans_eq (by ring)

theorem Retained.no_small {G q : ℕ} (h : Retained R P Q m d) (g : R^15 ∣ G)
    (jp : 0 < j) (ju : j ≤ R^2) (qp : 0 < q) (qu : q ≤ R^2) :
    ¬ (G:ℤ) ∣ q * (3*(j:ℤ)*m*d) := by
  intro dv
  have rp : 0 < R := by linarith [h.large]
  obtain ⟨e,he⟩ := h.dyadic
  have e5 : R^5 = 2^(e*5) := by rw [pow_mul,← he]
  have z : (R:ℤ) ∣ (R^5:ℕ) := by exact_mod_cast dvd_pow_self R (by decide : 5 ≠ (0:ℕ))
  have t : ((R^5:ℕ):ℤ) ∣ 3*q*j := by
    apply dyadic_three (b:=G) (x:=m) (y:=d) e5 (by rw [← pow_mul];exact g)
      (fun u => h.mfree (dvd_trans z u)) (fun u => h.dfree (dvd_trans z u))
    convert dv using 1
    ring
  have f : R^5 ≤ 3*q*j := Nat.le_of_dvd (by positivity) (by exact_mod_cast t)
  have e' := Nat.mul_le_mul qu ju
  linarith only [f,e',Nat.mul_le_mul_right (R^4) h.large,show 0 < R^4 by positivity]

theorem Retained.mode {x : ℝ} (h : Retained R P Q m d) (hy : 100 ≤ Y)
    (yr : Y^4 ≤ R) (jp : 0 < j) (ju : j ≤ R^2) :
    ‖∑ i ∈ range (R^20), turnZ ((j:ℝ)*delta R P Q m d x i)‖ ≤ ((R^20:ℕ):ℝ)/Y := by
  have yp : 0 < Y := by linarith
  have rp : 0 < R := by linarith [h.large]
  have pp := h.pp
  have qp := h.qp
  have r1 : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have room : Y^60 ≤ ((R^20:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    apply le_trans _ (pow_le_pow_right₀ r1 (by decide : 15 ≤ 20))
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) yr 15
  obtain ⟨G,eq,gd,gu,gp⟩ := h.factor
  let v := (R:ℝ)^23*m*d
  let a := 3*(j:ℝ)*m*d/G
  let c := j*(6*x*v+3*v^2)*P/Q
  let b := j*(3*x^2*v+3*x*v^2+v^3)/Q
  have e (i : ℕ) : (j:ℝ)*delta R P Q m d x i = quadratic a c b i := by
    unfold delta quadratic a b c v
    rw [eq]; push_cast
    field_simp
    ring
  simp only [e]
  rw [le_div_iff₀ yp,mul_comm _ Y]
  by_contra! hg
  obtain ⟨q,hq,qu,p,hp⟩ := leading hy room hg.le
  have q2 : q ≤ R^2 := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact qu.trans ((grow hy (by decide : 7 ≤ 8)).trans (by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) yr 2))
  let z : ℤ := q*(3*(j:ℤ)*m*d)-p*G
  have small : |(z:ℝ)| < 1 := by
    rw [show (z:ℝ)=(q*a-p)*G by unfold z a; push_cast;field_simp,abs_mul,Nat.abs_cast]
    apply lt_of_le_of_lt (mul_le_mul hp (Nat.cast_le (α:=ℝ) |>.mpr gu)
      (by positivity) (by positivity))
    rw [div_mul_eq_mul_div,div_lt_one (by positivity),Nat.cast_pow,Nat.cast_pow,← pow_mul]
    have y5 : Y^18 ≤ (R:ℝ)^5 := (grow hy (by decide : 18 ≤ 20)).trans
      (by simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) yr 5)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right y5 (by positivity))
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by exact_mod_cast (show 1<R by linarith [h.large])) (by decide)
  have zz : z = 0 := by
    have : |z| < (1:ℤ) := by exact_mod_cast small
    exact abs_eq_zero.mp (le_antisymm (Int.le_of_lt_add_one this) (abs_nonneg _))
  apply h.no_small gd jp ju hq q2
  exact ⟨p,(sub_eq_zero.mp zz).trans (mul_comm _ _)⟩

end
end Niceness.Audit.UpperSlope
