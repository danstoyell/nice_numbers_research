import PairedSlopeArc
import PairedSlopeTests

/-!
# The two translates of the first slope

Here P = A P₀ = Q U. In the paired layout A = R^99, d < R^5.
The first order displacement has denominator A Q. Terms of higher
order are integral because A² divides U.
-/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 8000

variable {j P Q U K d A P₀ : ℕ} {X : ℝ}

def intercept (j P Q K h x : ℕ) : ℝ := K*((x+(h:ℝ))^j/(P*Q))

theorem Target.offset (t : Target X P Q U j) (base : P=A*P₀)
    (div : A^2∣U) (kp : 0<K) (d : ℕ) :
    Upper.Offset P K (intercept j P Q K 0) (intercept j P Q K (P₀*d)) (phase j (A*Q) d) := by
  have up := t.up
  have qp := t.qp
  have ap := Nat.pos_of_mul_pos_right (base ▸ t.pp)
  obtain ⟨g,eg⟩ := div
  have gp := Nat.pos_of_mul_pos_left (eg ▸ up)
  have e : P₀=A*Q*g := by
    apply Nat.eq_of_mul_eq_mul_left ap
    rw [← base,t.product,eg]
    ring
  intro x _
  rcases t.kind with rfl|rfl
  · refine ⟨g*d^2,?_⟩
    unfold intercept phase
    rw [base,e]
    norm_num
    field_simp
    ring
  refine ⟨3*x*g*d^2+P₀*g*d^3,?_⟩
  unfold intercept phase
  rw [base,e]
  norm_num
  field_simp
  ring

theorem Target.relative (t : Target X P Q U j) (base : P=A*P₀)
    (div : A^2∣U) (kp : 0<K) (dp : 0<d) (room : K^60 ≤ P) (short : 3*K^8*d < A*Q) :
    ∃ φ, Upper.ArcBound P K φ ∧
      Upper.Offset P K (intercept j P Q K 0) (intercept j P Q K (P₀*d)) φ := by
  have dv : A*Q ∣ P := by
    rw [t.product,mul_comm A]
    exact mul_dvd_mul_left _ (dvd_trans (dvd_pow_self A (by decide : (2:ℕ)≠0)) div)
  exact ⟨_,phase_arc t.kind dv kp dp room short,t.offset base div kp d⟩

end Niceness.Audit.PairedSlope
