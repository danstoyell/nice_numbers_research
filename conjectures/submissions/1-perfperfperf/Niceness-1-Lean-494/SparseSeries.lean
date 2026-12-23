import BlockSeries
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
variable {p : Params} {b n ℓ J : ℕ}

theorem least_cost (hJ : 0 < J) (hs : J*ℓ ≤ width p b n 2) (ht : J*ℓ ≤ width p b n 3)
    {τ : ℝ} (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1) (q : ℝ) (r : FreqPair) :
    τ^count p b n r q ≤ ∑ k : Fin J, (τ^J)^cost (code b ℓ q (k.val*ℓ) r) := by
  let f := fun k : Fin J => cost (code b ℓ q (k.val*ℓ) r)
  obtain ⟨j,hj,hm⟩ := exists_min_image univ f ⟨⟨0,hJ⟩,mem_univ _⟩
  have hle : J * f j ≤ count p b n r q := by
    have aux := (sum_le_sum hm).trans (cost_sum hs ht q r)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using aux
  apply le_trans _ (single_le_sum (f := fun k => (τ^J)^f k) (fun _ _ => by positivity) hj)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one ht0 ht1 hle

def price (b J ℓ : ℕ) (τ : ℝ) : ℝ :=
  J * ((1+(2*b+1)*τ^J)^(ℓ+ℓ) - 1)

theorem sum_at_ref (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (he : Even b) (hh : b-1 ≤ height p b)
    (hℓ : height p b ^ 2 < b^ℓ) (hJ : 0 < J) (hs : J*ℓ ≤ width p b n 2)
    (ht : J*ℓ ≤ width p b n 3) {τ : ℝ} (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1)
    {a : ℕ} (ha : a < b-1) :
    (∑ r ∈ offDiagonal p b, τ^count p b n r ((a:ℝ)/(b-1:ℕ))) ≤ price b J ℓ τ := by
  apply (sum_le_sum (fun r _ => least_cost hJ hs ht ht0 ht1 ((a:ℝ)/(b-1:ℕ)) r)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun k _ => block_series hf hb he hh (k.val*ℓ) hℓ ha
    (show 0 ≤ τ^J by positivity))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,price]

def few (p : Params) (b n M : ℕ) (r : FreqPair) : Prop :=
  ∃ a : ℕ, a < b-1 ∧ count p b n r ((a:ℝ)/(b-1:ℕ)) ≤ M
open scoped Classical in
def sparse (p : Params) (b n M : ℕ) := (offDiagonal p b).filter (few p b n M)

theorem sparse_bound {t : Target b} (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (he : Even b) (hh : b-1 ≤ height p b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (hℓ : height p b ^ 2 < b^ℓ) (hJ : 0 < J)
    (hs : J*ℓ ≤ width p b n 2) (ht : J*ℓ ≤ width p b n 3)
    {δ τ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1/2) (hlarge : 1 ≤ δ^2*b)
    {m M : ℕ} (hm : 1 ≤ δ * (m+1:ℕ))
    (hsmall : (exteriorSize p b:ℝ) + ((m+1)*M:ℕ) + 4 ≤ δ * b)
    (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1) (ht' : 4*Real.sqrt δ + 16*δ ≤ τ^2) :
    τ^2 * (∑ r ∈ sparse p b n M, ‖fourierSum p b n t r‖) ≤
      ((↑(b-1:ℕ):ℝ) * price b J ℓ τ) * Fintype.card (Orders p b n t) := by
  classical
  let F := fun r (a : ℕ) => τ^count p b n r ((a:ℝ)/(b-1:ℕ))
  have hpoint (r) (h : r ∈ sparse p b n M) :
      τ^2 * ‖fourierSum p b n t r‖ ≤
        (∑ a ∈ range (b-1), F r a) * Fintype.card (Orders p b n t) := by
    obtain ⟨a,ha,hc⟩ := (mem_filter.mp h).2
    apply (sparse_decay hb he hn hr hz r (ref_integer hb a) hp hd hlarge m hm
      (le_trans (by gcongr) hsmall) ht0 ht1 ht').trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact single_le_sum (f := F r) (fun _ _ => by unfold F; positivity) (mem_range.mpr ha)
  rw [mul_sum]
  apply (sum_le_sum hpoint).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : sparse p b n M ⊆ offDiagonal p b := filter_subset _ _
  apply (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => sum_nonneg (fun _ _ => by unfold F; positivity))).trans
  rw [sum_comm]
  apply (sum_le_sum (fun a ha => sum_at_ref hf hb he hh hℓ hJ hs ht ht0 ht1
    (mem_range.mp ha))).trans
  rw [sum_const,card_range,nsmul_eq_mul]

end Niceness.Audit.Joint.Perm
