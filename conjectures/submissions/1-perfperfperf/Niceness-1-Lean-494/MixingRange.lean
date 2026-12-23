import BlockPairs
noncomputable section
namespace Niceness.Audit.Joint
open Finset

theorem decay_per_pair {p : Params} {b n : ℕ} {t : Target b} (hf : b ∈ powTwoFamily)
    (hb : 2 ≤ b) (he : Even b) (hh : b-1 ≤ height p b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    {r : FreqPair} (h : r ∈ offDiagonal p b)
    {K ℓ : ℕ} (hℓ : height p b ^ 2 ≤ b^ℓ)
    (hs : K*(ℓ+2) ≤ width p b n 2) (ht : K*(ℓ+2) ≤ width p b n 3)
    (hsmall : 1000 * (exteriorSize p b + 2*K + 4) ≤ b) :
    ‖fourierSum p b n t r‖ ≤ (9999/10000:ℝ)^K * Fintype.card (Orders p b n t) := by
  have hi (i : Fin K) : i.val * (ℓ+2) + ℓ + 2 ≤ K * (ℓ+2) := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  choose a c hblock hg using fun i : Fin K =>
    block_witness hf hb he hh h hℓ ((hi i).trans hs) ((hi i).trans ht)
  have hd : ∀ i ∈ (univ : Finset (Fin K)), ∀ j ∈ (univ : Finset (Fin K)), i ≠ j →
      Disjoint ({a i,c i} : Finset _) {a j,c j} := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hl,hu⟩ := hblock i x hxi
    obtain ⟨hl',hu'⟩ := hblock j x hxj
    rcases lt_or_gt_of_ne hij with h'|h'
    · have hle := Nat.mul_le_mul_right (ℓ+2) (show i.val+1 ≤ j.val from h')
      rw [Nat.succ_mul] at hle
      omega
    · have hle := Nat.mul_le_mul_right (ℓ+2) (show j.val+1 ≤ i.val from h')
      rw [Nat.succ_mul] at hle
      omega
  simpa only [card_univ,Fintype.card_fin] using
    Perm.pairs hb he hn hr hz r univ a c hd (fun i _ => hg i) (by simpa using hsmall)

theorem offDiagonal_bound (p : Params) (b : ℕ) :
    (offDiagonal p b).card ≤ (height p b + 1)^4 := by
  have hf : (fractions p b).card ≤ (height p b + 1)^2 := by
    unfold fractions
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,sq]
  apply (card_le_card (sdiff_subset (s := allFrequencies p b) (t := diagonal b))).trans
  rw [allFrequencies,card_product,show (4:ℕ) = 2+2 by decide, pow_add]
  exact Nat.mul_le_mul hf hf

/-- A fully explicit sufficient numerical test, with no estimates on Fourier coefficients
as hypotheses. The direct count here works for moderate heights. -/
theorem permutation_numerical {p : Params} {b n : ℕ} {t : Target b} (hf : b ∈ powTwoFamily)
    (hb : 6 ≤ b) (he : Even b) (hh : b-1 ≤ height p b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    {K ℓ : ℕ} (hℓ : height p b ^ 2 ≤ b^ℓ)
    (hs : K*(ℓ+2) ≤ width p b n 2) (ht : K*(ℓ+2) ≤ width p b n 3)
    (hsmall : 1000 * (exteriorSize p b + 2*K + 4) ≤ b)
    (hscale : ((height p b:ℝ) + 1)^4 * (9999/10000:ℝ)^K ≤ 1) :
    5 * |tokenSum p b n t - mainPerInjection b (exteriorSize p b)| ≤
      mainPerInjection b (exteriorSize p b) := by
  apply unit_frequency_estimate hb he hh hn hr hz
  apply (sum_le_sum (fun r h => decay_per_pair hf (by omega) he hh hn hr hz h hℓ hs ht hsmall)).trans
  rw [sum_const,nsmul_eq_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply le_trans _ hscale
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast offDiagonal_bound p b) (by positivity)

end Niceness.Audit.Joint
