import PairedLayoutFinal
import WindowChoices

noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset Real Progression Many
open scoped Classical
variable {b L u t j a r : ℕ} {A B C D τ : ℝ}

theorem Pick.split (p : Pick L u j a t) (bp : 0<b) :
    ∃ G : ℕ, 0 < G ∧ Q b L u a t = (b^t)^2*G := by
  refine ⟨b^(q L u a t-2*t),by positivity,?_⟩
  have := p.lowerQ
  have := p.tu
  rw [Q,← pow_mul,← pow_add]
  congr 1
  unfold q
  omega

theorem Pick.clean (p : Pick L u j a t) (hb : 1000 ≤ b) :
    3*(X b u:ℝ)^300 ≤ R b u*(1/((b^t:ℕ):ℝ)^8) := by
  have bp : 0 < b := by omega
  have := p.tu
  have := p.up
  have e : 3*(X b u)^300*(b^t)^8 ≤ R b u := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ b)))
    rw [X,R,← pow_mul,← pow_mul,← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right bp (by unfold step;omega)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast e

theorem Pick.small (p : Pick L u j a t) (bp : 0<b) (e : 1/((b^t:ℕ):ℝ) ≤ τ) :
    ((b^t*b^u*H b u:ℕ):ℝ)/R b u ≤ τ := by
  have := p.tu
  apply le_trans _ e
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show b^t*b^u*H b u*b^t ≤ R b u by
    rw [R,H,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right bp (by unfold step;omega))

theorem Pick.rest (p : Pick L u j a t) (bp : 0<b) (e : 1/((b^t:ℕ):ℝ) ≤ τ) :
    loss b u+(H b u:ℝ)/Y b u+1/(((R b u)^5:ℕ):ℝ) ≤ (9*(count:ℝ)+2)*τ := by
  have := p.tu
  have h : (H b u:ℝ)/Y b u ≤ τ := by
    apply le_trans _ e
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show H b u*b^t ≤ Y b u by
      rw [H,Y,← pow_add]
      exact Nat.pow_le_pow_right bp (by omega))
  have v : 1/(((R b u)^5:ℕ):ℝ) ≤ τ := by
    apply le_trans _ e
    apply one_div_le_one_div_of_le (by positivity)
    rw [R,← pow_mul]
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right bp (by unfold step;omega))
  have d : loss b u ≤ 9*count*τ := by
    unfold loss
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ e
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show b^t ≤ (X b u)^2 by
      rw [X,← pow_mul]
      exact Nat.pow_le_pow_right bp (by omega))
  exact (add_le_add (add_le_add d h) v).trans_eq (by ring)

end Niceness.Audit.PairedLayout
