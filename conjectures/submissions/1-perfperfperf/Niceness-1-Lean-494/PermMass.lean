import PermCollision
import LargeSievePair

/-!
# Summing the dense off-diagonal contribution

Take two disjoint reserves, each of l places in each word. The large sieve
controls each reserve uniformly in the assigned tokens. Separated transpositions
control the rest. Thus only the factor b^(2l)/(2l)! is spent on the sum over
all frequencies, independently of the height once the spacing condition holds.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
variable {p : Params} {b n ℓ K M : ℕ} {t : Target b}

theorem segment_energy (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ) {s : ℕ}
    (h₂ : s+ℓ ≤ width p b n 2) (h₃ : s+ℓ ≤ width p b n 3) (e : Orders p b n t) :
    (∑ r ∈ allFrequencies p b, ‖blockSum (tone p b n t r) (segment h₂ h₃) e‖^2) ≤
      16 * (↑(b^ℓ:ℕ):ℝ)^2 * (2*ℓ).factorial := by
  let d := labels (segment h₂ h₃) e
  have h := large_sieve_pair hf hb hℓ s (fun y => (copies d y : ℂ))
  simp only [block_expansion]
  apply h.trans
  have cap := copies_energy d (labels_multiplicity (segment h₂ h₃) e)
  exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (2*(↑(b^ℓ:ℕ):ℝ))^2)).trans_eq (by ring)

private theorem reserve_product {α : Type*} (S : Finset α) (f g : α → ℝ)
    {C : ℝ} (hf : (∑ x ∈ S, f x ^ 2) ≤ C) (hg : (∑ x ∈ S, g x ^ 2) ≤ C) :
    (∑ x ∈ S, f x * g x) ≤ C := by
  have h : (∑ x ∈ S, 2 * (f x * g x)) ≤ ∑ x ∈ S, (f x ^ 2 + g x ^ 2) :=
    sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - g x)]
  rw [← mul_sum, sum_add_distrib] at h
  linarith

theorem dense_bound (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (he : Even b) (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ)
    (h₂ : 2*ℓ ≤ width p b n 2) (h₃ : 2*ℓ ≤ width p b n 3)
    (hroom : 2*(4*ℓ+2*K+1) ≤ width p b n 2)
    (hsmall : 1000*(exteriorSize p b + (4*ℓ+2*K)+4) ≤ b)
    (hM : 4*ℓ+2*K ≤ M) :
    ((2*ℓ).factorial:ℝ) * (∑ r ∈ offDiagonal p b \ sparse p b n M, ‖fourierSum p b n t r‖) ≤
      ((9999/10000:ℝ)^K * 16 * (↑(b^ℓ:ℕ):ℝ)^2) * Fintype.card (Orders p b n t) := by
  classical
  have a₂ : 0+ℓ ≤ width p b n 2 := by omega
  have a₃ : 0+ℓ ≤ width p b n 3 := by omega
  have c₂ : ℓ+ℓ ≤ width p b n 2 := by omega
  have c₃ : ℓ+ℓ ≤ width p b n 3 := by omega
  let u := segment a₂ a₃
  let v := segment c₂ c₃
  have dis : Disjoint (slots u) (slots v) := segment_disjoint a₂ a₃ c₂ c₃ (by omega)
  let S := offDiagonal p b \ sparse p b n M
  let W := fun (e : Orders p b n t) r =>
    ‖blockSum (tone p b n t r) u e‖ * ‖blockSum (tone p b n t r) v e‖
  have subset : S ⊆ allFrequencies p b := by
    intro r h
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have summed (e : Orders p b n t) :
      (∑ r ∈ S, W e r) ≤ 16 * (↑(b^ℓ:ℕ):ℝ)^2 * (2*ℓ).factorial := by
    refine (sum_le_sum_of_subset_of_nonneg subset (fun r _ _ => ?_)).trans ?_
    · unfold W; positivity
    · exact reserve_product _ _ _ (segment_energy hf hb hℓ a₂ a₃ e)
        (segment_energy hf hb hℓ c₂ c₃ e)
  have per (r : FreqPair) (hs : r ∈ S) :
      ((2*ℓ).factorial:ℝ)^2 * ‖fourierSum p b n t r‖ ≤
        (9999/10000:ℝ)^K * ∑ e : Orders p b n t, W e r := by
    obtain ⟨ho,hns⟩ := mem_sdiff.mp hs
    have key : ¬ few p b n M r := fun h => hns (mem_filter.mpr ⟨ho,h⟩)
    have eq : 2 * Fintype.card (Twin ℓ) = 4*ℓ := by rw [twin_card]; omega
    have hi := reserve_decay hb he hn hr hz r u v dis K (by rwa [eq]) (by rwa [eq])
      (fun a ha => by
        rw [eq]
        exact lt_of_le_of_lt hM (lt_of_not_ge fun hc => key ⟨a,ha,hc⟩))
    rw [twin_card] at hi
    exact hi
  have step := sum_le_sum per
  rw [← mul_sum, ← mul_sum, sum_comm (s := S) (t := univ)] at step
  have finish := step.trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun e _ => summed e)) (by positivity))
  rw [sum_const, card_univ, nsmul_eq_mul] at finish
  apply le_of_mul_le_mul_left _ (show 0 < ((2*ℓ).factorial:ℝ) by positivity)
  rw [← mul_assoc, ← sq]
  exact finish.trans_eq (by ring)

end Niceness.Audit.Joint.Perm
