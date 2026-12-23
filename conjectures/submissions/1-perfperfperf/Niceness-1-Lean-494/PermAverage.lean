import TokenKernel

/-!
# Averaging transpositions in disjoint sets of positions

Assignments are embeddings, so tokens can be distinguished even when their labels
agree. All the estimates below are finite sums. The positions outside a fixed set
supply a common population for averaging a coordinate in a second moment.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
open scoped ComplexConjugate

variable {P D : Type*} [DecidableEq P]

def move (i j : P) : (P ↪ D) ≃ (P ↪ D) where
  toFun e := (Equiv.swap i j).toEmbedding.trans e
  invFun e := (Equiv.swap i j).toEmbedding.trans e
  left_inv e := by ext x; change e (Equiv.swap i j (Equiv.swap i j x)) = _; simp
  right_inv e := by ext x; change e (Equiv.swap i j (Equiv.swap i j x)) = _; simp

theorem move_pivot (i j : P) (e : P ↪ D) : move i j e i = e j := by
  change e (Equiv.swap i j i) = _
  simp

theorem move_fixed {i j x : P} (hi : x ≠ i) (hj : x ≠ j) (e : P ↪ D) :
    move i j e x = e x := by
  change e (Equiv.swap i j x) = _
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

def Depends {R : Type*} (S : Finset P) (f : (P ↪ D) → R) : Prop :=
  ∀ e e', (∀ x ∈ S, e x = e' x) → f e = f e'

theorem Depends.fixed {R : Type*} {S : Finset P} {f : (P ↪ D) → R}
    (hf : Depends S f) {i j : P} (hi : i ∉ S) (hj : j ∉ S) (e : P ↪ D) :
    f (move i j e) = f e :=
  hf _ _ fun _ hx => move_fixed (ne_of_mem_of_not_mem hx hi) (ne_of_mem_of_not_mem hx hj) e

variable [Fintype P] [Fintype D]

/-- A Fourier bound on the token population remains valid, with a specified
loss, after removing any positions of a fixed set. -/
theorem available {U : D → ℂ} (hu : ∀ d, ‖U d‖ = 1)
    (hs : Fintype.card P = Fintype.card D) (E : Finset P) {ρ : ℝ}
    (h : ‖∑ d, U d‖ + E.card ≤ ρ * Eᶜ.card) (e : P ↪ D) :
    ‖∑ p ∈ Eᶜ, U (e p)‖ ≤ ρ * Eᶜ.card := by
  let f := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,hs⟩)
  have he : ∑ p, U (e p) = ∑ d, U d := f.sum_comp U
  rw [← he, ← sum_compl_add_sum E] at h
  have aux : ‖∑ p ∈ E, U (e p)‖ ≤ E.card := by
    simpa only [hu, sum_const, nsmul_eq_mul, mul_one] using
      (norm_sum_le E (fun p => U (e p)))
  have h' := norm_sub_le ((∑ p ∈ Eᶜ, U (e p)) + ∑ p ∈ E, U (e p)) (∑ p ∈ E, U (e p))
  rw [add_sub_cancel_right] at h'
  exact h'.trans ((add_le_add le_rfl aux).trans h)

/-- Reindexing one coordinate against every unused position controls mixed
moments against an arbitrary nonnegative weight on already exposed slots. -/
theorem cross {E R : Finset P} {W : (P ↪ D) → ℝ} {U : D → ℂ} {ρ : ℝ}
    (hu : ∀ d, ‖U d‖ = 1)
    (ha : ∀ e : P ↪ D, ‖∑ p ∈ Eᶜ, U (e p)‖ ≤ ρ * Eᶜ.card)
    (hfree : Eᶜ.Nonempty) (hw : Depends R W) (hn : ∀ e, 0 ≤ W e)
    (hr : R ⊆ E) {i j : P} (hi : i ∉ R) (hj : j ∈ E) (hne : i ≠ j) :
    (∑ e : P ↪ D, W e * (U (e i) * conj (U (e j))).re) ≤ ρ * ∑ e, W e := by
  let f := fun x e => W e * (U (e x) * conj (U (e j))).re
  have avg (x : P) (hx : x ∈ Eᶜ) : (∑ e, f x e) = ∑ e, f i e := by
    rw [← (move i x).sum_comp (f i)]
    have hn' := mem_compl.mp hx
    apply sum_congr rfl
    intro e _
    simp only [f, hw.fixed hi (show x ∉ R from fun h => hn' (hr h)), move_pivot,
      move_fixed hne.symm (ne_of_mem_of_not_mem hj hn')]
  have pos : (0:ℝ) < Eᶜ.card := by exact_mod_cast card_pos.mpr hfree
  apply le_of_mul_le_mul_left _ pos
  change (Eᶜ.card:ℝ) * (∑ e, f i e) ≤ _
  calc
    _ = ∑ x ∈ Eᶜ, ∑ e, f x e := by
      rw [sum_congr rfl avg, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm, mul_left_comm, mul_sum, mul_sum]
      apply sum_le_sum
      intro e _
      simp only [f, ← mul_sum, ← Complex.re_sum, ← sum_mul]
      have h := (Complex.re_le_norm ((∑ x ∈ Eᶜ, U (e x)) * conj (U (e j))))
      rw [norm_mul, Complex.norm_conj, hu, mul_one] at h
      exact (mul_le_mul_of_nonneg_left (h.trans (ha e)) (hn e)).trans_eq (by ring)

/-- Weighted second moment of an unnormalized sample from a free population.
Bounding just one coordinate in each cross term suffices here. -/
theorem moment {E R G : Finset P} {W : (P ↪ D) → ℝ} {U : D → ℂ} {ρ : ℝ}
    (hu : ∀ d, ‖U d‖ = 1)
    (ha : ∀ e : P ↪ D, ‖∑ p ∈ Eᶜ, U (e p)‖ ≤ ρ * Eᶜ.card)
    (hfree : Eᶜ.Nonempty) (hw : Depends R W) (hn : ∀ e, 0 ≤ W e)
    (hr : R ⊆ E) (hg : G ⊆ E) (hd : Disjoint G R) :
    (∑ e : P ↪ D, W e * ‖∑ i ∈ G, U (e i)‖^2) ≤
      G.card * (1 + ((G.card:ℝ)-1) * ρ) * ∑ e, W e := by
  let f := fun (i j : P) (e : P ↪ D) => W e * (U (e i) * conj (U (e j))).re
  have expand (e : P ↪ D) :
      W e * ‖∑ i ∈ G, U (e i)‖^2 = ∑ i ∈ G, ∑ j ∈ G, f i j e := by
    have h := Complex.mul_conj (∑ i ∈ G, U (e i))
    rw [Complex.normSq_eq_norm_sq] at h
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re] at h'
    rw [← h', map_sum, sum_mul, Complex.re_sum, mul_sum]
    simp only [mul_sum, Complex.re_sum, f]
  have row (i : P) (hi : i ∈ G) : (∑ j ∈ G, ∑ e, f i j e) ≤
      (1 + ((G.card:ℝ)-1) * ρ) * ∑ e, W e := by
    have rem := sum_le_card_nsmul (G.erase i) (fun j => ∑ e, f i j e) (ρ * ∑ e, W e)
      (fun j hj => cross hu ha hfree hw hn hr (disjoint_left.mp hd hi)
        (hg (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm)
    rw [nsmul_eq_mul, card_erase_of_mem hi,
      Nat.cast_sub (show 1 ≤ G.card from card_pos.mpr ⟨i,hi⟩), Nat.cast_one] at rem
    have diag (e : P ↪ D) : f i i e = W e := by
      unfold f; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hu, one_pow, mul_one]
    rw [← sum_erase_add _ _ hi]
    simp only [diag]
    exact (add_le_add_left rem _).trans_eq (by ring)
  simp only [expand]
  rw [sum_comm, mul_assoc]
  apply le_trans _ (show (∑ i ∈ G, (1 + ((G.card:ℝ)-1) * ρ) * ∑ e, W e) ≤ _
    from by rw [sum_const, nsmul_eq_mul])
  exact sum_le_sum fun i hi => by rw [sum_comm]; exact row i hi

/-- Convert the second moment into a bound for the average modulus. -/
theorem sample {E R G : Finset P} {W : (P ↪ D) → ℝ} {U : D → ℂ} {ρ θ : ℝ}
    (hu : ∀ d, ‖U d‖ = 1)
    (ha : ∀ e : P ↪ D, ‖∑ p ∈ Eᶜ, U (e p)‖ ≤ ρ * Eᶜ.card)
    (hfree : Eᶜ.Nonempty) (hw : Depends R W) (hn : ∀ e, 0 ≤ W e)
    (hr : R ⊆ E) (hg : G ⊆ E) (hd : Disjoint G R)
    (hp : G.Nonempty) (ht : 0 < θ)
    (ht' : 1 + ((G.card:ℝ)-1) * ρ ≤ θ^2 * G.card) :
    (∑ e : P ↪ D, W e * (‖∑ i ∈ G, U (e i)‖ / G.card)) ≤ θ * ∑ e, W e := by
  let X := fun (e : P ↪ D) => ‖∑ i ∈ G, U (e i)‖
  let n : ℝ := G.card
  have np : 0 < n := by unfold n; exact_mod_cast card_pos.mpr hp
  have h := moment hu ha hfree hw hn hr hg hd
  have hW : 0 ≤ ∑ e, W e := sum_nonneg fun e _ => hn e
  have h' : (∑ e, W e * X e ^ 2) ≤ (θ * n)^2 * ∑ e, W e := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hW)
    exact (mul_le_mul_of_nonneg_left ht' np.le).trans_eq (by unfold n; ring)
  apply le_of_mul_le_mul_left _ (show 0 < 2*θ*n^2 by positivity)
  calc
    _ ≤ ∑ e, (W e * X e^2 + (θ*n)^2 * W e) := by
      rw [mul_sum]
      apply sum_le_sum
      intro e _
      change 2*θ*n^2 * (W e * (X e / n)) ≤ _
      field_simp
      nlinarith only [mul_nonneg (hn e) (sq_nonneg (X e - θ*n))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact (add_le_add h' le_rfl).trans_eq (by ring)

end Niceness.Audit.Joint.Perm
