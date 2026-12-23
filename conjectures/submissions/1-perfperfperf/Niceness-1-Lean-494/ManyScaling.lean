import ManyRate

/-! # Superexponential separation at all fixed interior depths -/
noncomputable section
namespace Niceness.Audit.Many
open Real

variable {b m j H N r K : ℕ} {κ B : ℝ}

theorem choose_height (hκ : 0 < κ) (hH : 1 ≤ H) (hb : H ≤ b) (hK : K ≤ 4*b)
    (hr : κ*b ≤ r) (hl : exp ((4000*H+8)/κ) ≤ b) :
    ∃ X : ℝ, exp b ≤ X ∧ 2*X ≤ ((b^r:ℕ):ℝ) ∧
      2*X*(K * (H:ℝ)) ≤ ((b^r:ℕ):ℝ) ∧ (H:ℝ)^K ≤ X^(1/1000:ℝ) := by
  let X := exp (4000*H*(b:ℝ))
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hH.trans hb
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hbig : X * exp (8*(b:ℝ)) ≤ ((b^r:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hl r)
    unfold X
    rw [←exp_add,←exp_nat_mul,exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ (4000*H+8)/κ by positivity)
    rw [show κ*b*((4000*H+8)/κ) = (4000*H+8)*b by field_simp] at h
    linarith
  have hx := exp_pos (4000*H*(b:ℝ))
  have h₂ : 2 ≤ exp (b:ℝ) := by linarith [add_one_le_exp (b:ℝ)]
  have h₃ : (K:ℝ) ≤ exp (4*(b:ℝ)) := by
    linarith [add_one_le_exp (4*(b:ℝ)),show (K:ℝ) ≤ 4*b by exact_mod_cast hK]
  have h₄ : (H:ℝ) ≤ exp (b:ℝ) := by linarith [add_one_le_exp (b:ℝ),show (H:ℝ) ≤ b by exact_mod_cast hb]
  refine ⟨X,exp_le_exp.mpr ?_,?_,?_,?_⟩
  · nlinarith
  · refine le_trans ?_ hbig
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hx.le
    linarith [add_one_le_exp (8*(b:ℝ))]
  · refine le_trans ?_ hbig
    rw [mul_comm 2 X,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply (mul_le_mul h₂ (mul_le_mul h₃ h₄ (by positivity) (by positivity))
      (by positivity) (by positivity)).trans
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith
  · have hh : (H:ℝ) ≤ exp H := by linarith [add_one_le_exp (H:ℝ)]
    apply (pow_le_pow_left₀ (by positivity) hh K).trans
    unfold X
    rw [←exp_nat_mul,←exp_mul,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right
      (show (K:ℝ) ≤ 4*b by exact_mod_cast hK) (Nat.cast_nonneg (α := ℝ) H)]

theorem rare_rate (hκ : 0 < κ) (hB : 0 < B)
    (hH : 4*exp ((B+4)/κ) ≤ H) (hp : 1 ≤ H)
    (hb : 400000000 ≤ b) (hh : H ≤ b) (hl : exp ((4000*H+8)/κ) ≤ b)
    (hN : 0 < N) (hj : j = 2 ∨ j = 3) (hm : b^m = N^j)
    (hm' : m+1 ≤ 4*b) (hrm : r ≤ m) (hK : K ≤ 4*b) (hr : κ*b ≤ r) (hk : κ*b ≤ K) :
    ((rare N b m j r H K).card:ℝ) ≤ exp (-B*b) * N := by
  obtain ⟨X,hX,hR,hR',hsmall⟩ := choose_height hκ hp hh hK hr hl
  have hA : 2*X ≤ ((b^m:ℕ):ℝ) := hR.trans
    (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) hrm)
  have hu : X ≤ (N:ℝ)^3 := by
    apply le_trans (b := ((b^m:ℕ):ℝ)) (by linarith [exp_pos (b:ℝ)])
    rw [hm,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast hN : (1:ℝ) ≤ N) (by omega)
  have h := count_rare hb hh hN hj hm hX hu (by linarith [exp_pos (b:ℝ)]) hR' hA
  exact (cancel_moment hp hsmall h).trans (mul_le_mul_of_nonneg_right
    (rate_bound hκ hB hH hk hm') (Nat.cast_nonneg _))

end Niceness.Audit.Many
