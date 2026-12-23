import WeylCorrelation
import WeylRecurrence

/-!
# A simultaneous inverse theorem for a large quadratic sum

First difference to detect the leading coefficient. Then translate by
multiples of the small denominator and freeze the quadratic term. This
second step retains the original linear coefficient, including any
lower degree terms coming from an earlier difference.
-/

namespace Niceness.Audit.Weyl
set_option maxRecDepth 3000
open Finset JointHeight Niceness.C3
noncomputable section
variable {K a c d : ℝ} {N : ℕ}

theorem grow {r s : ℕ} (hk : 100 ≤ K) (h : r ≤ s) : K^r ≤ K^s :=
  pow_le_pow_right₀ (by linarith) h

theorem bigpower {r : ℕ} (hk : 100 ≤ K) (h : 1 ≤ r) : 100 ≤ K^r :=
  hk.trans (by simpa using grow hk h)

theorem absorb {r s : ℕ} {w : ℝ} (hk : 100 ≤ K) (hw : w ≤ 100) (h : r < s) : w*K^r ≤ K^s := by
  have kp : 0 < K := by linarith
  apply le_trans _ (grow hk h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hw.trans hk) (by positivity)

theorem shift_plain {M B : ℕ} {P : ℝ → ℝ} (hk : 0 < K)
    (hwin : 4*K*B*M ≤ N) (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, turnZ (P n)‖) :
    (N:ℝ)*M ≤ 2*K * ‖∑ n ∈ range N, ∑ j ∈ range M, turnZ (P (n+B*j))‖ := by
  have t := shift_large (M:=M) (B:=B) (N:=N) (V:=0) (Z:=fun _ => 1)
    (f:=fun n => turnZ (P n)) hk (by simp [turn_norm]) (by simp) (by simp)
    (by linarith) (by simpa using h)
  simpa using t

def quadratic (a c d n : ℝ) := a*n^2+c*n+d

theorem leading (hk : 100 ≤ K) (hn : K^60 ≤ N)
    (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, turnZ (quadratic a c d n)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^7 ∧ NearInteger (q*a) (K^18/N^2) := by
  have kp : 0 < K := by linarith
  have np : 0 < (N:ℝ) := by linarith only [hn,bigpower hk (by decide : 1≤60)]
  obtain ⟨M,mp,mu,ml⟩ := window (show 0 < K^2 by positivity)
    ((absorb hk (by norm_num : (2:ℝ)≤100) (by decide : 2 < 60)).trans hn)
  have hwin : 4*K*(1:ℕ)*M ≤ N := by
    push_cast
    linarith only [mu,mul_le_mul_of_nonneg_right (show 4*K ≤ K^2 by nlinarith) mp.le]
  have e := shift_plain (P:=quadratic a c d) kp hwin h
  obtain ⟨z,_,S,hs,hcard,hit⟩ := many_correlations
    (fun n i => quadratic a c d ((n:ℝ)+i)) (fun _ => 1) (by simp) hk np mp (by simpa using e)
  have near : ∀ i ∈ S, NearInteger ((2*a)*i + -(2*a*z)) (10*K^3/N) := by
    intro i hi
    apply linear_inverse (c:=a*((i:ℝ)^2-z^2)+c*(i-z:ℝ)) (by positivity) np
    convert hit i hi using 3
    apply sum_congr rfl
    intro n _
    congr 1
    unfold quadratic
    ring
  have hM : (K^3)^2 ≤ M := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*K^2 by positivity)
    linarith only [ml,hn,absorb hk (by norm_num : (2:ℝ)≤100) (by decide : 8 < 60)]
  have he : (K^3)^4 * (10*K^3/N) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one np]
    linarith only [hn,absorb hk (by norm_num : (10:ℝ)≤100) (by decide : 15 < 60)]
  obtain ⟨t,tp,tu,p,hp⟩ := recurrence (bigpower hk (by decide : 1≤3)) hM
    (by positivity) he hs hcard near
  refine ⟨2*t,by positivity,?_,p,?_⟩
  · push_cast
    linarith only [tu,absorb hk (by norm_num : (2:ℝ)≤100) (by decide : 6 < 7)]
  push_cast
  rw [show 2*(t:ℝ)*a = t*(2*a) by ring]
  apply hp.trans
  rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have b := mul_le_mul_of_nonneg_right ml (show 0 ≤ 10*K^15 * N by positivity)
  have f := mul_le_mul_of_nonneg_right (absorb hk (by norm_num : (20:ℝ)≤100)
    (by decide : 17 < 18)) (show 0 ≤ (N:ℝ)*M by positivity)
  linarith only [b,f]

theorem freeze {q M : ℕ} (hk : 100 ≤ K) (hn : 0 < (N:ℝ)) (hm : M*K^30 ≤ N)
    (hq : (q:ℝ) ≤ K^7) (ha : NearInteger (q*a) (K^18/N^2)) :
    ∀ n ∈ range N, ∀ j ∈ range M,
      ‖turnZ (quadratic a c d ((n+q*j:ℕ):ℝ)) -
        turnZ (quadratic a c d n) * turnZ (q*c*j)‖ ≤ 1/(4*K) := by
  have kp : 0 < K := by linarith
  obtain ⟨p,hp⟩ := ha
  intro n nh j jh
  have nl := Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp nh).le
  have jl := Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp jh).le
  have qj : (q:ℝ)*j ≤ N := by
    apply le_trans _ hm
    rw [mul_comm]
    exact mul_le_mul jl (hq.trans (grow hk (by decide))) (by positivity) (by positivity)
  let T := 2*n*j+q*j^2
  have t : (T:ℝ) ≤ 3*N*M := by
    unfold T
    push_cast
    have e := mul_le_mul nl jl (by positivity) hn.le
    have u := mul_le_mul qj jl (by positivity) hn.le
    linarith only [e,u]
  rw [← turn_add,← mul_one (turnZ (quadratic a c d n + q*c*j)),← turn_int (p*T),← turn_add]
  apply (turn_lip _ _).trans
  rw [show quadratic a c d ((n+q*j:ℕ):ℝ) - (quadratic a c d n + q*c*j + ((p*T:ℤ):ℝ))
      = (q*a-p) * T by unfold T quadratic; push_cast; ring,abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hp t (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 16)).trans
  field_simp
  have e := mul_le_mul_of_nonneg_left (show 192*K^19 ≤ K^30 by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hk 2
    apply le_trans _ (grow hk (by decide : 21 ≤ 30))
    linarith only [mul_le_mul_of_nonneg_right (show 192 ≤ K^2 by linarith) (pow_pos kp 19).le])
    (show 0 ≤ (M:ℝ) by positivity)
  linarith only [hm,e]

theorem quadratic_inverse (hk : 100 ≤ K) (hn : K^60 ≤ N)
    (h : (N:ℝ) ≤ K * ‖∑ n ∈ range N, turnZ (quadratic a c d n)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K^7 ∧ NearInteger (q*a) (K^18/N^2) ∧
      NearInteger (q*c) (K^32/N) := by
  have kp : 0 < K := by linarith
  have np : 0 < (N:ℝ) := by linarith only [hn,bigpower hk (by decide : 1≤60)]
  obtain ⟨q,qp,qu,qa⟩ := leading hk hn h
  obtain ⟨M,mp,mu,ml⟩ := window (show 0 < K^30 by positivity)
    ((absorb hk (by norm_num : (2:ℝ)≤100) (by decide : 30 < 60)).trans hn)
  have hwin : 4*K*q*M ≤ N := by
    apply le_trans _ mu
    rw [mul_comm (M:ℝ)]
    apply mul_le_mul_of_nonneg_right _ mp.le
    linarith only [mul_le_mul_of_nonneg_left qu kp.le,absorb hk
      (by norm_num : (4:ℝ)≤100) (by decide : 8 < 30)]
  have e := shift_plain (P:=quadratic a c d) kp hwin h
  have t := extract_linear (f:=fun n => turnZ (quadratic a c d n))
    (g:=fun j => turnZ (q*c*j)) kp np (by simp [turn_norm])
    (by simpa using e) (freeze hk np mu qu qa)
  obtain ⟨p,hp⟩ := linear_inverse (c:=0) (x:=q*c) (K:=4*K)
    (by positivity) mp (by simpa using t)
  refine ⟨q,qp,qu,qa,p,hp.trans ?_⟩
  rw [div_le_div_iff₀ mp np]
  linarith only [mul_le_mul_of_nonneg_left ml kp.le,mul_le_mul_of_nonneg_right
    (absorb hk (by norm_num : (80:ℝ)≤100) (by decide : 31 < 32)) mp.le]

end
end Niceness.Audit.Weyl
