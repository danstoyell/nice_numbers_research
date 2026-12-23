import ProgressionRate
import ProgressionFixed

/-! # A uniform constant for the loss on retained rows -/
noncomputable section
namespace Niceness.Audit.Progression

variable {b K B R M L H J G : ℕ} {C τ η E ε ζ : ℝ} {I : Finset (Fin b)}

def factor (k d : ℕ) : ℝ := priceFactor (k+d) + edgeFactor k d

theorem factor_pos (k d : ℕ) : 0 < factor k d := by
  have := Many.endpoint_nonneg k
  unfold factor edgeFactor priceFactor
  positivity

theorem allowance_le (k d : ℕ) (bp : 0 < B) (kb : K ≤ B) (gp : 0 < G)
    (split : M=B^2*G) (cut : J=B^4) (tp : 0<τ) (tu : τ ≤ 1)
    (bl : 1/(B:ℝ) ≤ τ) (e : E ≤ 1/(B:ℝ)^8) (z : ζ ≤ 1/(B:ℝ)^8)
    (small : ε ≤ τ*(τ/64)^(k+d)) (rp : 0 < R) (hr : ((K*L*H:ℕ):ℝ)/R ≤ τ) :
    allowance R M K L H J G k d τ E ε ζ ≤ factor k d * τ := by
  rw [factor, add_mul]
  exact add_le_add (price_rate (k+d) bp kb gp split cut tp tu bl e z small) (fees_rate k d rp hr)

theorem allowance_small (I : Finset (Fin b)) (k d : ℕ) (cp : 1 ≤ C)
    (tp : 0<τ) (h : allowance R M K L H J G k d τ E ε ζ ≤ factor k d * τ)
    (s : (C ^ (4*b))^(2^(k+d)) * (factor k d * τ) ≤ η^(2^(k+d))) :
    (C ^ (4*I.card))^(2^(k+d)) * allowance R M K L H J G k d τ E ε ζ ≤ η^(2^(k+d)) := by
  have hn : 0 ≤ C := zero_le_one.trans cp
  have ic : I.card ≤ b := (Finset.card_le_univ I).trans_eq (Fintype.card_fin _)
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (C ^ (4*I.card))^(2^(k+d)))).trans
  apply le_trans _ s
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ cp (Nat.mul_le_mul_left _ ic)) _) (mul_nonneg (factor_pos k d).le tp.le)

end Niceness.Audit.Progression
