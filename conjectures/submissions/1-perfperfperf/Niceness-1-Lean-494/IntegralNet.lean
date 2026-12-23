import IntegralCompress

/-!
# A finite net in mean absolute error for the dual cube functions
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real
open scoped BigOperators ComplexConjugate

theorem disc_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Finset ℂ, (∀ q ∈ Q, ‖q‖ ≤ 1) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ q ∈ Q, ‖z-q‖ ≤ δ := by
  obtain ⟨t,ht,hfin,hcover⟩ := (isCompact_closedBall (0:ℂ) 1).finite_cover_balls hδ
  refine ⟨hfin.toFinset, fun q hq => ?_, ?_⟩
  · simpa [Metric.mem_closedBall] using ht (hfin.mem_toFinset.mp hq)
  · intro z hz
    have ht' := hcover (show z ∈ Metric.closedBall (0:ℂ) 1 by simpa [Metric.mem_closedBall])
    obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp ht'
    exact ⟨q,hfin.mem_toFinset.mpr hq,(by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp h).le)⟩

theorem prod_gap {α : Type*} (s : Finset α) (f g : α → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) {δ : ℝ}
    (h : ∀ x, ‖f x - g x‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hb : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ s, f j) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
    linarith [(mul_le_of_le_one_right (norm_nonneg (f i - g i)) hb).trans (h i),
      (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih]

variable {G I J : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype J] [Nonempty J]
  {j : ℕ} {Q : Finset ℂ}

theorem cube_gap (s : Finset (Vertex j)) (a c : Vertex j → G → ℂ)
    (ha : ∀ ω y, ‖a ω y‖ ≤ 1) (hc : ∀ ω y, ‖c ω y‖ ≤ 1) {δ : ℝ}
    (h : ∀ ω y, ‖a ω y - c ω y‖ ≤ δ) :
    ∑ x, ‖cube s a x - cube s c x‖ ≤ s.card * ((Fintype.card G : ℝ) * δ) := by
  calc
    _ ≤ ∑ _x : G, s.card * δ := by
      apply sum_le_sum
      intro x _
      rw [cube, cube, ← expect_sub_distrib]
      refine (norm_average _).trans ?_
      apply Finset.expect_le (by exact univ_nonempty)
      intro k _
      exact prod_gap _ _ _ (fun _ => ha _ _) (fun _ => hc _ _) (fun _ => h _ _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

def faces (j : ℕ) := (univ : Finset (Vertex j)).erase ∅

def oriented (f : G → ℂ) (ω : Vertex j) (y : G) :=
  if Even ω.card then f y else conj (f y)

omit [Fintype G] [AddCommGroup G] in
theorem oriented_norm {f : G → ℂ} (hf : Energy.Bounded f) (ω : Vertex j) (y : G) :
    ‖oriented f ω y‖ ≤ 1 := by
  unfold oriented
  split <;> simpa using hf y

open Classical in
def net (E : I × J ≃ G) (Q : Finset ℂ) (j : ℕ) : Finset (G → ℂ) :=
  univ.image (fun d : Vertex j → I → J × ↥Q =>
    fun x => Energy.clip (cube (faces j) (fun ω => compress E (d ω)) x))

omit [Nonempty J] in
theorem net_size (E : I × J ≃ G) (Q : Finset ℂ) (j : ℕ) :
    (net E Q j).card ≤ ((Fintype.card J * Q.card)^Fintype.card I)^(2^j) := by
  classical
  unfold net
  apply card_image_le.trans_eq
  simp [Vertex]

omit [Nonempty J] in
theorem net_bound (E : I × J ≃ G) {u : G → ℂ} (hu : u ∈ net E Q j) :
    Energy.Bounded u := by
  classical
  obtain ⟨d,_,rfl⟩ := mem_image.mp hu
  exact fun _ => Energy.clip_norm _

theorem net_covers (E : I × J ≃ G) (hQ : ∀ q ∈ Q, ‖q‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ q ∈ Q, ‖z-q‖ ≤ δ)
    (hbig : (2 * Fintype.card J * (Fintype.card J : ℝ)^(faces j).card)^2 ≤
      (Fintype.card G : ℝ) * δ^2)
    {f : G → ℂ} (hf : Energy.Bounded f) :
    ∃ u ∈ net E Q j, ∑ x, ‖Dual.dual j f x - u x‖ ≤
      2 * (faces j).card * ((Fintype.card G : ℝ) * δ) := by
  classical
  choose a ha using fun (ω : Vertex j) (y : G) => hq _ (oriented_norm hf ω y)
  have hmem (ω : Vertex j) (y : G) := (ha ω y).1
  have hs : ∀ ω ∈ faces j, ω.Nonempty := fun ω hω =>
    nonempty_iff_ne_empty.mpr (mem_erase.mp hω).1
  obtain ⟨d,hd⟩ := compress_cube E hQ a hmem hs hδ hbig
  have hg := cube_gap (faces j) (oriented f) a (oriented_norm hf)
    (fun ω y => hQ _ (hmem ω y)) (fun ω y => (ha ω y).2)
  let v := cube (faces j) (fun ω => compress E (d ω))
  refine ⟨fun x => Energy.clip (v x), mem_image.mpr ⟨d,mem_univ _,rfl⟩,?_⟩
  have hn (x : G) : ‖Dual.dual j f x - Energy.clip (v x)‖ ≤ ‖Dual.dual j f x - v x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Energy.clip_nearer (Dual.dual_bound j hf x) _)
  refine (sum_le_sum (fun x _ => hn x)).trans ?_
  change ∑ x, ‖cube (faces j) (oriented f) x - v x‖ ≤ _
  apply (mean_triangle _ (cube (faces j) a) _).trans
  refine (add_le_add hg hd).trans_eq ?_
  ring

end Niceness.Audit.Circle
