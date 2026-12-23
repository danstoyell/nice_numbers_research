import ProgressionAllowance

/-! # An explicit sufficient budget for the single-target estimate -/
noncomputable section
namespace Niceness.Audit.Strip
open Finset Progression

variable {R K L H T G k d b : ℕ} {τ ε C η : ℝ}

def loss (k d : ℕ) := priceFactor (k+d) + 2*edgeFactor k d

theorem loss_pos (k d : ℕ) : 0 < loss k d := by
  have he := Many.endpoint_nonneg k
  unfold loss priceFactor edgeFactor
  positivity

theorem cost (I : Finset (Fin b)) (kp : 0 < K) (gp : 0 < G) (split : T=K^2*G)
    (rp : 0 < R) (tp : 0 < τ) (tu : τ ≤ 1) (kl : 1/(K:ℝ) ≤ τ)
    (hr : ((K*L*H:ℕ):ℝ)/R ≤ τ) (small : ε ≤ τ*(τ/64)^(k+d))
    (cp : 1 ≤ C)
    (cap : (C^b)^(2^(k+d)) * (loss k d * τ) ≤ η^(2^(k+d))) :
    (C ^ I.card)^(2^(k+d)) *
      (price T K (K^4) G (k+d) τ (1/(K:ℝ)^8) (512*ε) (1/(K:ℝ)^8)
        + fees R (K*L*H) k d ((d:ℝ)*(2048*τ*R))) ≤ η^(2^(k+d)) := by
  have c0 := zero_le_one.trans cp
  have ic : I.card ≤ b := (card_le_univ I).trans_eq (Fintype.card_fin _)
  apply le_trans _ cap
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ cp ic) _)
      (mul_nonneg (loss_pos k d).le tp.le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [loss,add_mul]
  apply add_le_add (price_rate _ kp le_rfl gp split rfl tp tu kl le_rfl le_rfl small)
  rw [show (2048:ℝ)*τ=1024*(2*τ) by ring, show 2*edgeFactor k d * τ = edgeFactor k d * (2*τ) by ring]
  exact fees_rate k d rp (hr.trans (by linarith))

end Niceness.Audit.Strip
