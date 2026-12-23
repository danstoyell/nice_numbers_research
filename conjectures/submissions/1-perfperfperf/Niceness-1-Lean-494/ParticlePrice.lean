import ParticleAggregate

noncomputable section
namespace Niceness.Audit.Particle
open Finset Real
variable {K b s t n H R U m P : ℕ}

theorem mass_cost (hb : 1000 ≤ b) (hs : s ≤ b^3) (ht : 10*(2^n*m) ≤ t) :
    (b*(1280*((s:ℝ)+1)))^(2^n*m) ≤ ((b^t:ℕ):ℝ) := by
  have bp : (1000:ℝ) ≤ b := by exact_mod_cast hb
  have bo : (1:ℝ) ≤ b := by linarith
  have c : (s:ℝ)+1 ≤ 2*b^3 := by
    linarith [one_le_pow₀ bo (n:=3),show (s:ℝ) ≤ b^3 by exact_mod_cast hs]
  have e : (2560:ℝ) ≤ (b:ℝ)^6 := by
    apply le_trans _ (pow_le_pow_right₀ bo (show 2 ≤ 6 by decide))
    nlinarith
  have q : b*(1280*((s:ℝ)+1)) ≤ (b:ℝ)^10 := by
    calc
      _ ≤ b*(1280*(2*(b:ℝ)^3)) := by gcongr
      _ = 2560*(b:ℝ)^4 := by ring
      _ ≤ (b:ℝ)^6*(b:ℝ)^4 := by gcongr
      _ = _ := by ring
  rw [Nat.cast_pow]
  apply le_trans _ (pow_le_pow_right₀ bo ht)
  rw [pow_mul (b:ℝ) 10]
  exact pow_le_pow_left₀ (by positivity) q _

theorem loss_cost (hk : 1000 ≤ K) (hm : 2^n*m ≤ K) (hn : 2^n ≤ K)
    (hr : 0<R) (hu : K^20 ≤ U) (hh : K^20*H ≤ R) (P : ℕ) :
    loss n H R U m P ≤ (P:ℝ)/(K:ℝ)^16 := by
  have kp : (1000:ℝ) ≤ K := by exact_mod_cast hk
  have k0 : (0:ℝ)<K := by linarith
  have k1 : (1:ℝ)≤K := by linarith
  have k2 : (2106:ℝ) ≤ (K:ℝ)^3 :=
    le_trans (by nlinarith : (2106:ℝ) ≤ (K:ℝ)^2) (pow_le_pow_right₀ k1 (by decide))
  have eu : (K:ℝ)^20 ≤ U := by exact_mod_cast hu
  have eh : (H:ℝ) ≤ R/(K:ℝ)^20 := by
    rw [le_div_iff₀ (by positivity),mul_comm];exact_mod_cast hh
  have en : (2:ℝ)^n ≤ K := by exact_mod_cast hn
  have em : (2:ℝ)^n*m ≤ K := by exact_mod_cast hm
  calc
    _ = P*((2:ℝ)^n*m*(2098*(1/(U:ℝ))*R)+2^n*8*H)/R := by unfold loss;ring
    _ ≤ P*((K:ℝ)*(2098*(1/(K:ℝ)^20)*R)+K*8*(R/(K:ℝ)^20))/R := by
      gcongr
    _ = (P:ℝ)*2106/(K:ℝ)^19 := by field_simp;ring
    _ ≤ (P:ℝ)*((K:ℝ)^3)/(K:ℝ)^19 := by gcongr
    _ = _ := by field_simp

end Niceness.Audit.Particle
