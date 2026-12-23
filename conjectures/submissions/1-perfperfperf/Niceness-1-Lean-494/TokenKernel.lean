import Words

/-! # Reduction to a centered kernel summed over distinguishable tokens -/
noncomputable section
namespace Niceness.Audit.Joint
open Finset Filter
open scoped Topology

theorem paired_sum (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem inventory_sum {b : ℕ} (he : Even b) (t : Target b) :
    ∑ i, inventory b t i = b := by
  cases t with
  | none => simp [inventory]
  | some u =>
    obtain ⟨⟨i,j⟩,hm⟩ := u
    have hne : i ≠ j := (mem_swaps.mp hm).2.2
    have pair (k : ℕ) : qty i j (2*k) + qty i j (2*k+1) = 2 := by
      simp [qty, show (2*k+1)/2 = k by omega]
      split_ifs <;> omega
    obtain ⟨m,h⟩ := he
    have hb : b = 2*m := by omega
    change (∑ i' : Fin b, qty i j i'.val) = b
    rw [Fin.sum_univ_eq_sum_range (qty i j), hb, paired_sum]
    simp only [pair, sum_const, card_range, smul_eq_mul, mul_comm m 2]

theorem list_total {b : ℕ} (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    ∑ i : Fin b, w.count i.val = w.length := by
  induction w with
  | nil => simp
  | cons a l ih =>
    have ha := hw a (List.mem_cons_self)
    have key := ih (fun d h => hw d (List.mem_cons_of_mem _ h))
    have q (i : Fin b) : (a::l).count i.val =
        l.count i.val + if i = ⟨a,ha⟩ then 1 else 0 := by
      by_cases h : a = i.val
      · simp [h]
      · simp [Fin.ext_iff, h, Ne.symm h]
    simp [q, sum_add_distrib, key]

theorem shell_valid (p : Params) {b : ℕ} (hb : 2 ≤ b) (n j : ℕ) :
    ∀ d ∈ shell p b n j, d < b := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact Nat.digits_lt_base hb (List.mem_of_mem_take h)
  · exact Nat.digits_lt_base hb (List.mem_of_mem_drop h)

def Room (p : Params) (b n : ℕ) : Prop :=
  2*guard p b ≤ len b (n^2) ∧ 2*guard p b ≤ len b (n^3)

theorem size_facts (p : Params) {b n : ℕ} (hb : 2 ≤ b) (he : Even b)
    (hn : n ∈ A b) (ht : Room p b n) (t : Target b) :
    (∑ d, inventory b t d) = (∑ d, exteriorCount p b n d) + Fintype.card (Positions p b n) ∧
    Fintype.card (Positions p b n) = b - exteriorSize p b := by
  have len' := ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1
  have ht' : ∀ d ∈ shell p b n 2 ++ shell p b n 3, d < b := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact shell_valid p hb n 2 d h
    · exact shell_valid p hb n 3 d h
  unfold exteriorCount
  rw [inventory_sum he, list_total _ ht']
  have card : Fintype.card (Positions p b n) = width p b n 2 + width p b n 3 := by
    unfold Positions
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [card]
  simp only [List.length_append,
    shell, List.length_take, List.length_drop, exteriorSize, width]
  unfold Room len at ht
  unfold len at len' ⊢
  omega

def asPair (p : Params) (b n : ℕ) (w : Positions p b n → Fin b) : ℕ × ℕ :=
  let z := (unpack p b n).symm w
  (z.1.val,z.2.val)

def score (p : Params) (b n : ℕ) (w : Positions p b n → Fin b) : ℝ :=
  weight p b n (asPair p b n w)

theorem local_as_sum (p : Params) {b : ℕ} (hb : 2 ≤ b) (he : Even b) (n : ℕ)
    (t : Target b) :
    localValue p b n t = factor t *
        ∑ w ∈ Completion.completions (Positions p b n) (inventory b t) (exteriorCount p b n),
          score p b n w := by
  rw [← sum_words p hb he n t (score p b n)]
  unfold localValue strings
  rw [sum_product, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro a _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [score, asPair, Equiv.symm_apply_apply]

def tokenSum (p : Params) (b n : ℕ) (t : Target b) : ℝ :=
  let R := inventory b t - exteriorCount p b n
  ∑ e : Positions p b n ↪ Completion.Tokens R, score p b n (fun a => Completion.label R (e a))

theorem local_tokens (p : Params) {b n : ℕ} (hb : 2 ≤ b) (he : Even b)
    (hn : n ∈ A b) (ht : Room p b n) (t : Target b) :
    localValue p b n t = assignments p b n t * tokenSum p b n t := by
  rw [local_as_sum p hb he, ← multiplicity]
  have eq := Completion.weighted_completion (inventory b t) (exteriorCount p b n)
    (size_facts p hb he hn ht t).1 (score p b n)
  simp only [nsmul_eq_mul] at eq
  exact eq

/-- Only the permutation sum on residual tokens requires an estimate.
No estimate is needed when there is no compatible exterior injection. -/
def TokenMixing (p : Params) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    ∀ n ∈ A b, Room p b n ∧ ∀ t : Target b, 0 < assignments p b n t →
      |tokenSum p b n t - mainPerInjection b (exteriorSize p b)| ≤
        δ * mainPerInjection b (exteriorSize p b)

theorem pointwise_of_tokens (p : Params) (h : TokenMixing p) : PermutationEstimate p := by
  intro δ hδ
  obtain ⟨B,hB⟩ := h δ hδ
  refine ⟨B+2, ?_⟩
  intro b hf hb t n hn
  have he : Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact even_two.pow_of_ne_zero (by omega)
  obtain ⟨hr,hm⟩ := hB b hf (by omega) n hn
  have hz := (assignments_bounds p b n t).1
  rw [local_tokens p (by omega) he hn hr t, model, mul_comm (mainPerInjection _ _),
      ← mul_sub, abs_mul, abs_of_nonneg hz, mul_left_comm δ]
  rcases hz.eq_or_lt with heq | hpos
  · simp [← heq]
  · exact mul_le_mul_of_nonneg_left (hm t hpos) hz

theorem from_tokens (p : Params) (hd : Discrepancy p) (ht : TokenMixing p)
    (he : ExteriorEstimate p) :
    Niceness.conj1 ∧ Tendsto observedRatio (atTop ⊓ 𝓟 powTwoFamily) (𝓝 4) :=
  combined p hd (pointwise_of_tokens p ht) he

end Niceness.Audit.Joint
