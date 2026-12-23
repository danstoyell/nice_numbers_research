import PairedNumbers

noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real Progression Many
open scoped Classical
variable {b L u t j a r : ℕ} {A B C D : ℝ}

theorem numeric (p : Pick L u j a t) (hb : 1000 ≤ b) (hc : 1 ≤ C)
    (rate : WindowRate.Rates (depth r) count B C A D)
    (big : exp (A*b) ≤ ((b^t:ℕ):ℝ)) :
    ∃ G, Budget b u t (Q b L u a t) r G B C D (exp (-A*b))
      (WindowRate.target (B+10) b) (1/((b^t:ℕ):ℝ)^8) := by
  have bp : 0 < b := by omega
  have rp := pow_pos bp (step u)
  have e := UpperLayout.lower_of_exp big
  have he := p.small bp e
  have cap : 4*((b^t*b^u*H b u:ℕ):ℝ)/R b u ≤ 4*exp (-A*b) := by
    rw [mul_div_assoc];gcongr
  have tp := exp_pos (-A*b)
  have tu := rate.upper b bp
  have lvl : exp ((B+10)*b) ≤ ((b^u:ℕ):ℝ) := by
    apply le_trans _ (big.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right bp p.tu)))
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right rate.grow (Nat.cast_nonneg _)
  have low : 1/(R b u:ℝ) ≤ exp (-A*b) := by
    apply le_trans _ e
    apply one_div_le_one_div_of_le (by positivity)
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right bp (by have := p.tu;unfold step;omega))
  obtain ⟨G,gp,eq⟩ := p.split bp
  refine ⟨G,lvl,rate.dp,hc,gp,by positivity,p.clean hb,low,tu,?_,?_,?_,?_,?_⟩
  · linarith only [cap,tu]
  · exact (mul_le_mul_of_nonneg_left cap (endpoint_nonneg _)).trans (rate.endp b bp)
  · unfold WindowRate.target;positivity
  · have z := (p.rest bp e).trans (rate.outer b bp)
    have h : 0 < exp (-(B+10)*b)^4 := by positivity
    unfold WindowRate.target at *
    linarith only [z,h]
  · intro n hn m hm
    have h := allowance_le (depth r) n (pow_pos bp t) le_rfl gp eq rfl tp
      (by linarith : exp (-A*b) ≤ 1) e le_rfl le_rfl (rate.eps b bp n hn) rp he
    exact (mul_le_mul_of_nonneg_left h (by have : 0≤C := zero_le_one.trans hc; positivity)).trans
      (rate.small b bp n hn m hm)

end Niceness.Audit.PairedLayout
