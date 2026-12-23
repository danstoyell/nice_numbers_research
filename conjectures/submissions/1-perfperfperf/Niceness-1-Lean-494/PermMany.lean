import PermBands

/-!
# The many-small-mask estimate from the unprojected product estimate

Split the designated slots by their positions in the fixed length band.
Replace the core masks by characters when enough designated slots stay in
the exterior. Otherwise the absolute Fourier estimate gives the full saving.
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint Joint.Perm

variable {p : Params} {b n s ℓ : ℕ} {lam rate : ℝ} {f : Masks b}

theorem many_band (hf : b ∈ powTwoFamily) (hb : 100 ≤ b)
    (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ) (hfit : 16*ℓ ≤ b) (hsize : 16*(ℓ:ℝ) ≤ lam*b)
    (hl : 0 < lam) (hr : 0 < rate) (hu : ∀ i, Contour.Bounded (f i))
    (S : Finset (Fin b)) (hs : lam*b ≤ S.card)
    (hw : ∀ i ∈ S, Weak (f i) (exp (-(4*rate/lam))))
    (hA : ∀ g : Masks b, (∀ i, Contour.Bounded (g i)) →
      ∀ T ⊆ S, lam/2*b ≤ T.card → (∀ i ∈ T, g i = f i) →
        ‖bandSum b s g‖ ≤ exp (-rate*b) * (A b).card) :
    ‖∑ n ∈ band b s, projectedProduct p b n f‖ ≤ 4*(exp (-rate*b) * (A b).card) := by
  by_cases h : (band b s).Nonempty
  · obtain ⟨m,hm⟩ := h
    obtain ⟨hma,hml,hms⟩ := band_root (by omega) hm
    have room := fun k (hk : k ∈ A b) => has_room h0 h1 hf hk
    have hmr := room m hma
    let T := S \ slots (address hml hmr)
    by_cases hout : lam/2*b ≤ T.card
    · obtain ⟨w₂,w₃,_⟩ := long_cores hf hb hma h0 h1
      apply exterior_bound hml hmr hms room hf (by omega) hℓ (by omega) (by omega)
        hu (by positivity)
      intro g hg heq
      exact hA g hg T sdiff_subset hout (fun i hi => heq i (mem_sdiff.mp hi).2)
    apply local_projected_sum (by positivity)
    intro k hk
    obtain ⟨hka,hkl,hks⟩ := band_root (by omega) hk
    have hkr := room k hka
    obtain ⟨w₂,w₃,_⟩ := long_cores hf hb hka h0 h1
    have card : (innerSlots hkl hkr S).card + T.card = S.card := by
      rw [same_inner_count hkl hkr hml hmr (hks.trans hms.symm)]
      exact inner_count hml hmr S
    let a := (innerSlots hkl hkr S).card - 4*ℓ
    have keep : lam*b ≤ 4*(a:ℝ) := by
      have e : (S.card:ℝ) ≤ a + 4*(ℓ:ℝ) + T.card := by
        exact_mod_cast (show S.card ≤ a + 4*ℓ + T.card by unfold a; omega)
      linarith
    have small : exp (-(4*rate/lam)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    refine (inside_bound hkl hkr hf (by omega) hℓ (by omega) (by omega) hu
      (exp_pos _).le small S hw).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change exp (-(4*rate/lam)) ^ a ≤ _
    rw [← exp_nat_mul,exp_le_exp]
    field_simp
    linarith [mul_le_mul_of_nonneg_left keep hr.le]
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, norm_zero]
    positivity

theorem many_of_actual (hc : 1 ≤ p.C₀) (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (h : ActualMany) : ManyEstimates p := by
  intro lam rate hl hr
  let r := rate+1
  have hr' : 0 < r := by unfold r; positivity
  obtain ⟨t,d,hd,N,hN⟩ := h (lam/2) r (by positivity) hr'
  obtain ⟨δ,hδ,M,hM⟩ := real_fourier (ε := exp (-(4*r/lam))) (by positivity)
  obtain ⟨L,hL⟩ := reserve_size hc hl
  refine ⟨max t 2,min d δ,by positivity,N+M+L+100,?_⟩
  intro b hf hb inst f hu S hs hS
  obtain ⟨ℓ,hℓ,hfit,hsize⟩ := hL b (by omega)
  have hw (i : Fin b) (hi : i ∈ S) : Weak (f i) (exp (-(4*r/lam))) :=
    hM b (by omega) (f i) (hu i) ((hS i hi 2 le_rfl (le_max_right _ _)).trans (min_le_right _ _))
  have hA (s : ℕ) (g : Masks b) (hg : ∀ i, Contour.Bounded (g i))
      (T : Finset (Fin b)) (hT : T ⊆ S) (hs' : lam/2*b ≤ T.card)
      (heq : ∀ i ∈ T, g i = f i) : ‖bandSum b s g‖ ≤ exp (-r*b) * (A b).card := by
    apply hN b hf (by omega) s g hg T hs'
    intro i hi
    rw [heq i hi]
    exact fun j hj hj' => (hS i (hT hi) j hj (hj'.trans (le_max_left _ _))).trans (min_le_left _ _)
  have actual (s : ℕ) : ‖bandSum b s f‖ ≤ exp (-r*b) * (A b).card := by
    apply hA s f hu S Subset.rfl _ (fun _ _ => rfl)
    linarith [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) b)]
  have proj (s : ℕ) := many_band hf (by omega) h0 h1 hℓ hfit hsize hl hr' hu S hs hw (hA s)
  apply (functional_bound hf (exp_pos _).le actual proj).trans
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast (by omega : 100 ≤ b)
  have he : 10 ≤ exp (b:ℝ) := by linarith [add_one_le_exp (b:ℝ)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  unfold r
  congr 1
  ring

end Niceness.Audit.Circle
