import ManyTight

/-! # Freezing two rational phases to detect the linear coefficient -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl JointHeight Niceness.C3
set_option maxRecDepth 4000
variable {K a c d u : ℝ} {N M q : ℕ}

theorem cubic_freeze (hk : 100 ≤ K) (hn : 0 < (N:ℝ)) (hm : M*K^300 ≤ N)
    (hq : (q:ℝ) ≤ K^122) (hc : NearInteger (q*c) (K^257/N^2))
    (ha : NearInteger (q*a) (K^257/N^3)) (n : ℕ) (hn' : n ∈ range N)
    (j : ℕ) (hj : j ∈ range M) :
    ‖turnZ (poly a c d u ((n+q*j:ℕ):ℝ)) - turnZ (poly a c d u n) * turnZ (q*d*j)‖ ≤
      1/(4*K) := by
  have kp : 0 < K := by linarith
  let S := (2*n + q*j)*j
  let T := (3*n^2+3*n*(q*j)+(q*j)^2)*j
  have en : (n:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hn').le
  have ej : (j:ℝ) ≤ M := by exact_mod_cast (mem_range.mp hj).le
  have et : (q:ℝ)*j ≤ N := by
    rw [mul_comm]
    exact (mul_le_mul ej (hq.trans (grow hk (by decide : 122 ≤ 300)))
      (by positivity) (by positivity)).trans hm
  have es : (S:ℝ) ≤ 3*N*M := by
    unfold S
    push_cast
    apply mul_le_mul _ ej (by positivity) (by positivity)
    linarith
  have eu : (T:ℝ) ≤ 7*N^2*M := by
    unfold T
    push_cast
    apply mul_le_mul _ ej (by positivity) (by positivity)
    linarith only [pow_le_pow_left₀ (by positivity) en 2,pow_le_pow_left₀ (by positivity) et 2,
      mul_le_mul en et (by positivity) hn.le]
  obtain ⟨A,hA⟩ := ha
  obtain ⟨C,hC⟩ := hc
  rw [←turn_add,←mul_one (turnZ (poly a c d u n + q*d*j)),←turn_int (A*T+C*S),←turn_add]
  apply (turn_lip _ _).trans
  rw [show poly a c d u ((n+q*j:ℕ):ℝ) - (poly a c d u n + q*d*j + ((A*T+C*S:ℤ):ℝ)) =
      (q*a-A)*T+(q*c-C)*S by unfold poly T S; push_cast; ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 16)).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hA eu (by positivity) (by positivity)) (mul_le_mul hC es (by positivity) (by positivity)))
    (by norm_num : (0:ℝ) ≤ 16)).trans
  have hg : 640*K^258 ≤ K^300 := by
    apply le_trans _ (grow hk (by decide : 2+258 ≤ 300))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hh := (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) M)).trans hm
  field_simp
  linarith only [hh]

end Niceness.Audit.Many
