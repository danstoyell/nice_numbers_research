import PairedSlopeDetect
import UpperSlopeSelect
import UpperPair

/-!
# Arc masses for paired offsets

The square case is an exact character sum. The cubic case only needs
the inverse bound at level K and integrality of the denominator.
-/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open Niceness.C3 (turnZ)
open scoped Classical
set_option maxRecDepth 8000

variable {j P B K d : ℕ}

def phase (j B d : ℕ) (x : ℕ) : ℝ := j*d*(x:ℝ)^(j-1)/B

theorem phase_cap (kind : j=2 ∨ j=3) (div : B∣P) (kp : 100≤K)
    (dp : 0<d) (room : K^60 ≤ P) (short : 3*K^8*d < B) :
    FourierCap P K (phase j B d) := by
  have bp := Nat.zero_le _ |>.trans_lt short
  have k : 100 ≤ (K:ℝ) := by exact_mod_cast kp
  have k1 : 1<(K:ℝ) := by linarith
  have pp : 0<P := (show 0<K^60 by positivity).trans_le room
  have small (q a : ℕ) (qu : q≤K^7) (au : a≤K) :
      q*(3*a*d)<B := by
    apply lt_of_le_of_lt _ short
    rw [show q*(3*a*d)=3*(q*a)*d by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.mul_le_mul qu au).trans_eq
      (by ring)))
  intro a ap au
  rcases kind with rfl|rfl
  · have lt : 2*a*d<B := by linarith [small 1 a (by exact one_le_pow₀ (by omega)) au]
    obtain ⟨g,e⟩ := div
    have gp : 0<g := Nat.pos_of_mul_pos_left (e ▸ pp)
    have t (i : ℕ) : a*phase 2 B d i = i*(((2*a*d*g:ℕ):ℝ)/P) := by
      unfold phase
      rw [e]
      norm_num
      field_simp
    have lt' : 2*a*d*g<P := by rw [e];exact Nat.mul_lt_mul_of_pos_right lt gp
    simp only [t,character_zero (by positivity) lt',norm_zero]
    positivity
  let c : ℤ := 3*a*d
  have t (i : ℕ) : a*phase 3 B d i = quadratic ((c:ℝ)/B) 0 0 i := by
    unfold phase c quadratic
    norm_num
    ring
  simp only [t]
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_contra! large
  have p : (K:ℝ)^60 ≤ P := by exact_mod_cast room
  obtain ⟨q,qp,qu,e⟩ := leading k p large.le
  have ql : q≤K^7 := by exact_mod_cast qu
  have v : (K:ℝ)^18/P^2*B < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity),sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      ((pow_lt_pow_right₀ k1 (by decide : 18<60)).trans_le p)
      (by exact_mod_cast Nat.le_of_dvd pp div) (by positivity) (by positivity)
  have dv : B∣q*(3*a*d) := by
    have h := detected (a:=c) bp e v
    unfold c at h
    exact_mod_cast h
  exact (small q a ql au).not_ge (Nat.le_of_dvd (by positivity) dv)

theorem phase_arc (kind : j=2 ∨ j=3) (div : B∣P) (kp : 0<K)
    (dp : 0<d) (room : K^60 ≤ P) (short : 3*K^8*d < B) :
    Upper.ArcBound P K (phase j B d) := by
  intro y
  by_cases kl : 100≤K
  · exact arc_bound kp (phase_cap kind div kl dp room short) y
  apply le_trans (Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (card_range _)))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ 512)) (by positivity)

end Niceness.Audit.PairedSlope
