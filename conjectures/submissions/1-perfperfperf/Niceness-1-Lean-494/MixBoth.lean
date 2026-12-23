import MixConstants
import PermMass
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Real Finset
variable {b n m ℓ J K : ℕ} {p : Params} {κ δ τ : ℝ} {t : Target b}

theorem two_ranges (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (he : Even b)
    (hc : 1 ≤ p.C₀) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t)
    (hJ : 0 < J) (hfit : 10*(J*ℓ) ≤ b)
    (hlen : 4*(p.C₀+1)*b ≤ ℓ * log (b:ℝ))
    (hprice : (↑(b-1:ℕ):ℝ) * price b J ℓ τ ≤ τ^2/2)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (ht' : 4*sqrt δ + 16*δ ≤ τ^2)
    (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hlarge : 1 ≤ δ^2*b) (hm : 1 ≤ δ*(m+1:ℕ))
    (hsmall : 1000*(exteriorSize p b + (4*ℓ+2*K)+4) ≤ b)
    (hsmall' : (exteriorSize p b:ℝ) + ((m+1)*(4*ℓ+2*K):ℕ) + 4 ≤ δ*b)
    (h2 : b ≤ 10*width p b n 2) (h3 : b ≤ 10*width p b n 3)
    (hscale : (9999/10000:ℝ)^K * 16 * (↑(b^ℓ:ℕ):ℝ)^2 ≤ ((2*ℓ).factorial:ℝ)/2) :
    (∑ r ∈ offDiagonal p b, ‖fourierSum p b n t r‖) ≤ Fintype.card (Orders p b n t) := by
  classical
  let M := 4*ℓ+2*K
  let B : ℝ := Fintype.card (Orders p b n t)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hl := sufficient_length hb hc hlen
  have hl' : height p b ^ 2 < b^ℓ := by
    apply lt_of_lt_of_le _ hl
    have hu : height p b ^ 2 < (height p b + 1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact hu.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hsp : (∑ r ∈ sparse p b n M, ‖fourierSum p b n t r‖) ≤ B/2 := by
    apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    have h := sparse_bound hf hb he (height_large p hc b) hn hr hz hl' hJ
      (by omega) (by omega) hd hd1 hlarge hm hsmall' ht.le ht1 ht'
    exact h.trans ((mul_le_mul_of_nonneg_right hprice hB).trans_eq (by ring))
  have hde : (∑ r ∈ offDiagonal p b \ sparse p b n M, ‖fourierSum p b n t r‖) ≤ B/2 := by
    have hfac : 0 < ((2*ℓ).factorial:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hfac
    have h := dense_bound hf hb he hn hr hz hl (by omega) (by omega)
      (by omega) hsmall (le_refl M)
    exact h.trans ((mul_le_mul_of_nonneg_right hscale hB).trans_eq (by ring))
  have hsub : sparse p b n M ⊆ offDiagonal p b := filter_subset _ _
  rw [← sum_sdiff hsub]
  exact (add_le_add hde hsp).trans_eq (add_halves B)

end Niceness.Audit.Joint.Perm
