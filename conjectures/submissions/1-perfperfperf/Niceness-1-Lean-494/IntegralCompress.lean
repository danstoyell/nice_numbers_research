import IntegralMatrix

/-!
# Compress all vertices, one at a time

Block size stays fixed as the order of the group grows. Each step can use
the previous compressed columns, with a fixed bound for their product.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real
open scoped BigOperators

variable {G I J : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype J] [Nonempty J]
  {j : ℕ} {Q : Finset ℂ}

omit [AddCommGroup G] in
theorem mean_triangle (f g h : G → ℂ) :
    ∑ x, ‖f x - h x‖ ≤ (∑ x, ‖f x - g x‖) + ∑ x, ‖g x - h x‖ := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (h x)

def mix (E : I × J ≃ G) (a : Vertex j → G → ℂ) (t : Finset (Vertex j))
    (d : Vertex j → I → J × ↥Q) (ω : Vertex j) : G → ℂ :=
  if ω ∈ t then compress E (d ω) else a ω

theorem compress_subset (E : I × J ≃ G) (hQ : ∀ q ∈ Q, ‖q‖ ≤ 1)
    (a : Vertex j → G → ℂ) (ha : ∀ ω y, a ω y ∈ Q)
    {s : Finset (Vertex j)} (hs : ∀ ω ∈ s, ω.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hbig : (2 * Fintype.card J * (Fintype.card J : ℝ)^s.card)^2 ≤
      (Fintype.card G : ℝ) * δ^2)
    (t : Finset (Vertex j)) (ht : t ⊆ s) :
    ∃ d : Vertex j → I → J × ↥Q, ∑ x, ‖cube s a x - cube s (mix E a t d) x‖ ≤
      t.card * ((Fintype.card G : ℝ) * δ) := by
  classical
  have hJ : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨j'⟩ := ‹Nonempty J›
    refine ⟨fun ω _ => (j',⟨a ω 0,ha _ _⟩),?_⟩
    simp [show mix E a ∅ (fun ω _ => (j',⟨a ω 0,ha _ _⟩)) = a by ext; simp [mix]]
  | @insert ω t hω ih =>
    obtain ⟨d,hd⟩ := ih (subset_insert _ _ |>.trans ht)
    let m := mix E a t d
    have hms : ∀ γ ∈ s, ∀ y, ‖m γ y‖ ≤ Fintype.card J := by
      intro γ _ y
      unfold m mix
      split
      · exact compress_norm _ _ hQ _
      · exact (hQ _ (ha _ _)).trans hJ
    have hωs := ht (mem_insert_self ω t)
    obtain ⟨c,hc⟩ := sparse_matrix E hQ (a ω) (ha ω) hδ (entry s m ω)
      (entry_bound hJ hms (hs ω hωs)) hbig
    let d' := Function.update d ω c
    have hnew : mix E a (insert ω t) d' = Function.update m ω (compress E c) := by
      funext γ
      by_cases he : γ = ω
      · simp [he, mix, d']
      · simp [he, mix, d', m]
    have hold : Function.update m ω (a ω) = m := by
      have h : a ω = m ω := by simp [m, mix, hω]
      rw [h, Function.update_eq_self]
    simp_rw [← cube_col m hωs, hold] at hc
    refine ⟨d',?_⟩
    rw [hnew, card_insert_of_notMem hω, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (mean_triangle _ (cube s m) _).trans (add_le_add hd hc)

theorem compress_cube (E : I × J ≃ G) (hQ : ∀ q ∈ Q, ‖q‖ ≤ 1)
    (a : Vertex j → G → ℂ) (ha : ∀ ω y, a ω y ∈ Q)
    {s : Finset (Vertex j)} (hs : ∀ ω ∈ s, ω.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hbig : (2 * Fintype.card J * (Fintype.card J : ℝ)^s.card)^2 ≤
      (Fintype.card G : ℝ) * δ^2) :
    ∃ d : Vertex j → I → J × ↥Q,
      ∑ x, ‖cube s a x - cube s (fun ω => compress E (d ω)) x‖ ≤
        s.card * ((Fintype.card G : ℝ) * δ) := by
  obtain ⟨d,hd⟩ := compress_subset E hQ a ha hs hδ hbig s (Subset.refl _)
  have he : cube s (mix E a s d) = cube s (fun ω => compress E (d ω)) := by
    funext x
    apply expect_congr rfl
    intro h _
    exact prod_congr rfl fun ω hω => by simp [mix, hω]
  exact ⟨d, by rwa [he] at hd⟩

end Niceness.Audit.Circle
