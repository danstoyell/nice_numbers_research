import ManyRoute
import WeylLarge

/-! # A cubic phase with arbitrary real coefficients -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight Niceness.C3
set_option maxRecDepth 4000

variable {K a c d u : ℝ} {N M z i q : ℕ}

def poly (a c d u x : ℝ) := a*x^3+c*x^2+d*x+u

theorem detect_pair (hk : 100 ≤ K) (hn : K^200 ≤ N) (hi : i ≤ N) (hz : z ≤ N)
    (h : (N:ℝ) ≤ K^3 * ‖∑ n ∈ range N, turnZ
      (poly a c d u (n+i:ℝ) - poly a c d u (n+z:ℝ))‖) :
    ∃ q : ℕ, Detect K (2*c) (3*a) N z i q := by
  let A := 3*a*((i:ℝ)-z)
  let C := 2*c*((i:ℝ)-z)
  have hp : 0 < (N:ℝ) := by linarith only [bigpower hk (by decide : 1≤200),hn]
  have e (n : ℕ) : poly a c d u (n+i:ℝ) - poly a c d u (n+z:ℝ) =
      quadratic A (C+((i+z:ℕ):ℝ)*A) (poly a c d u i - poly a c d u z) n := by
    unfold A C quadratic poly
    push_cast
    ring
  simp only [e] at h
  have hN : (K^3)^60 ≤ N := by rw [←pow_mul]; exact (grow hk (by decide)).trans hn
  obtain ⟨r,hr,hu,ha,hc⟩ := quadratic_inverse (bigpower hk (by decide : 1≤3)) hN h
  have hh : ((i+z:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show i+z ≤ 2*N by omega)
  exact ⟨r,hr,by rwa [←pow_mul] at hu,unshear hk hp hh ha hc⟩

theorem many_detections (hk : 100 ≤ K) (hn : K^200 ≤ N)
    (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, turnZ (poly a c d u n)‖) :
    ∃ M z q : ℕ, K^50 ≤ M ∧ (N:ℝ) ≤ 2*M*K^8 ∧ 0 < q ∧ (q:ℝ) ≤ K^21 ∧
      ∃ S ⊆ range M, (M:ℝ) ≤ K^25*S.card ∧ ∀ i ∈ S, Detect K (2*c) (3*a) N z i q := by
  have kp : 0 < K := by linarith
  have hp : 0 < (N:ℝ) := by linarith only [bigpower hk (by decide : 1≤200),hn]
  obtain ⟨M,hM,hm,hm',hwin⟩ := shift_window hk (by norm_num;linarith : ((1:ℕ):ℝ) ≤ K)
    hn (by decide : 0 < 1) (by have n1 : 1 ≤ N := Nat.cast_pos.mp hp; norm_num; exact n1)
  norm_num at hm hm' hwin
  have mp : 0 < (M:ℝ) := (pow_pos kp _).trans_le hM
  have e := shift_plain (P := poly a c d u) kp
    (by norm_num;linarith only [hwin,mul_nonneg kp.le mp.le] : 4*K*((1:ℕ):ℝ)*M ≤ N) h
  obtain ⟨z,hz,S,hS,hs,ht⟩ := many_correlations (fun n i => poly a c d u (n+i:ℝ))
    (fun _ => 1) (by simp) hk hp mp (by simpa using e)
  have hM' : M ≤ N := by exact_mod_cast hm'
  obtain ⟨q,hq,hu,T,hT,hc,ht'⟩ := common_multiplier hk hs (fun i hi =>
    detect_pair hk hn ((mem_range.mp (hS hi)).le.trans hM')
      ((mem_range.mp hz).le.trans hM') (ht i hi)) mp
  exact ⟨M,z,q,hM,hm,hq,hu,T,hT.trans hS,hc,ht'⟩

theorem tighten {L : ℝ} {S : Finset ℕ} (hk : 100 ≤ K) (hn : 0 < (N:ℝ)) (hL : K^200 ≤ L)
    (hM : K^50 ≤ M) (hm : (N:ℝ) ≤ 2*M*K^8) (hs : S ⊆ range M)
    (hc : (M:ℝ) ≤ K^25*S.card) (hh : ∀ i ∈ S, NearInteger (q*(a*((i:ℝ)-z))) (K^97/L)) :
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ K^50 ∧ NearInteger (t*(q*a)) (K^206/(L*N)) := by
  have kp : 0 < K := by linarith
  have lp : 0 < L := (pow_pos kp _).trans_le hL
  have mp : 0 < (M:ℝ) := (pow_pos kp _).trans_le hM
  have hit (i : ℕ) (hi : i ∈ S) : NearInteger (q*a*i+ -(q*a*z)) (K^97/L) := by
    rw [←sub_eq_add_neg,←mul_sub,mul_assoc]
    exact hh i hi
  have err : (K^25)^4*(K^97/L) ≤ 1 := by
    rw [←mul_div_assoc,div_le_one lp,←pow_mul,←pow_add]
    exact (grow hk (by decide)).trans hL
  obtain ⟨t,ht,hu,h'⟩ := recurrence (bigpower hk (by decide : 1≤25))
    (by rw [←pow_mul]; exact hM) (by positivity) err hs hc hit
  refine ⟨t,ht,by rwa [←pow_mul] at hu,near_le h' ?_⟩
  rw [←mul_div_assoc,←pow_mul,←pow_add,←div_div]
  rw [div_le_div_iff₀ mp hn,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ lp.le
  apply (mul_le_mul_of_nonneg_left hm (pow_pos kp 197).le).trans
  rw [show K^197*(2*M*K^8) = 2*K^205*M by ring]
  exact mul_le_mul_of_nonneg_right (absorb hk (by norm_num) (by decide)) mp.le

end Niceness.Audit.Many
