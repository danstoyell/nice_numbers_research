import LowSieve

/-! Passing from the unconditioned bound to the actual number of roots. -/
namespace Niceness.Audit.Core
open Finset Real
noncomputable section

theorem small_log {x : ℝ} (hx : 0 < x) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b → 0 < b → 3*log b ≤ x*b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-log (x/6) / (x/6))
  refine ⟨N,?_⟩
  intro b hb bp
  have t := (div_le_iff₀ (by positivity : 0 < x/6)).mp
    (hN.le.trans (by exact_mod_cast hb : (N:ℝ) ≤ b))
  have q := log_le_self (show 0 ≤ (x/6)*b by positivity)
  rw [log_mul (by positivity) (by positivity)] at q
  linarith

variable {b M D : ℕ} {x : ℝ}

theorem rate_lower (dp : 0 < D) (hb : 100*D ≤ b) :
    (b:ℝ) ≤ 10*D*(((rootLen b/D-1:ℕ):ℝ)) := by
  let k := rootLen b/D
  have a : rootLen b < (k+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have hl : b ≤ 5*rootLen b+1 := by unfold rootLen;omega
  have k1 : 1 ≤ k := by unfold k; rw [Nat.le_div_iff_mul_le dp]; omega
  have h : (k-1)*D+D=k*D := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel k1]
  have z : b ≤ 10*D*(k-1) := by
    rw [Nat.add_mul] at a
    rw [mul_assoc, mul_comm D (k-1)]
    omega
  exact_mod_cast z

theorem normalize (hf : b ∈ powTwoFamily) (hb : 512 ≤ b) (dp : 0 < D)
    (hd : 100*D ≤ b) (hp : 0 < M) (hx : 0 < x)
    (hm : 20*D*x ≤ log M) (hl : 3*log b ≤ x*b) :
    (b:ℝ)*((b:ℝ)^rootLen b/(M:ℝ)^(rootLen b/D-1)) ≤ exp (-x*b)*(A b).card := by
  have bp : 0 < b := by omega
  have hA : (b:ℝ)^rootLen b ≤ (b:ℝ)^2*(A b).card := by
    have h : b^rootLen b ≤ b^2*(A b).card := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Low.full_sieve hf hb))
      rw [← pow_add, Nat.add_sub_of_le (by unfold rootLen; omega)]
    exact_mod_cast h
  let n := rootLen b/D-1
  have e : (b:ℝ)^3 ≤ exp (-x*b)*(M:ℝ)^n := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_exp, log_pow]
    have h := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    have u := mul_le_mul_of_nonneg_left (rate_lower dp hd) hx.le
    change x*b ≤ x*(10*D*(n:ℝ)) at u
    norm_num
    linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (b:ℝ)*((b:ℝ)^2*(A b).card) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (b:ℝ)^3*(A b).card := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (A b).card) using 1
      unfold n
      ring

end
end Niceness.Audit.Core
