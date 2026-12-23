import PermExterior
import ChooseBlocks

/-!
# From two lengths to the normalized discrepancy functional
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint Joint.Perm

variable {p : Params} {b n s ℓ : ℕ} {R : ℝ} {f : Masks b}

theorem band_root (hb : 2 ≤ b) (h : n ∈ band b s) :
    n ∈ A b ∧ Valid b n ∧ len b (n^2) = s := by
  obtain ⟨hn,hs⟩ := mem_filter.mp h
  exact ⟨hn, ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1, hs⟩

theorem two_bands (hf : b ∈ powTwoFamily) (g : ℕ → ℂ)
    (h : ∀ s, ‖∑ n ∈ band b s, g n‖ ≤ R) : ‖∑ n ∈ A b, g n‖ ≤ 2*R := by
  let a := 2*rootLen b
  have eq : (A b).filter (fun n => ¬ len b (n^2) = a) = band b (a-1) := by
    ext n
    simp only [band,mem_filter]
    by_cases hn : n ∈ A b
    · have key := legal_bands hf hn
      dsimp only at key
      simp only [hn, true_and]
      unfold a
      omega
    · simp [hn]
  have split := sum_filter_add_sum_filter_not (A b) (fun n => len b (n^2) = a) g
  rw [eq] at split
  rw [← split,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h a) (h (a-1)))

theorem functional_bound (hf : b ∈ powTwoFamily) (hp : 0 ≤ R)
    (hA : ∀ s, ‖bandSum b s f‖ ≤ R * (A b).card)
    (hP : ∀ s, ‖∑ n ∈ band b s, projectedProduct p b n f‖ ≤ 4*(R * (A b).card)) :
    ‖functional p b (Contour.wordProduct f)‖ ≤ 10*R := by
  have actual := two_bands hf (fun n => Contour.wordProduct f (sample b (word b 2 3 n))) hA
  have proj := two_bands hf (fun n => projectedProduct p b n f) hP
  change ‖((∑ n ∈ A b, Contour.wordProduct f (sample b (word b 2 3 n))) -
      ∑ n ∈ A b, projectedProduct p b n f) / ((A b).card:ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  by_cases h : (A b).card = 0
  · rw [h, Nat.cast_zero,div_zero]; positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (A b).card)]
  exact (norm_sub_le _ _).trans ((add_le_add actual proj).trans_eq (by ring))

theorem long_cores (hf : b ∈ powTwoFamily) (hb : 100 ≤ b) (hn : n ∈ A b)
    (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20) :
    b ≤ 4*width p b n 2 ∧ b ≤ 4*width p b n 3 ∧
      b ≤ 2*Fintype.card (Positions p b n) := by
  have hg : 20*guard p b ≤ 3*rootLen b := by
    have h : ((guard p b):ℝ) ≤ 3*p.η*(rootLen b:ℝ) := Nat.floor_le (by positivity)
    have h' : 20 * ((guard p b):ℝ) ≤ 3*rootLen b := by
      linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (rootLen b))]
    exact_mod_cast h'
  have key := legal_bands hf hn
  dsimp only at key
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  unfold width
  omega

theorem reserve_size (hc : 1 ≤ p.C₀) {lam : ℝ} (hl : 0 < lam) :
    ∃ N : ℕ, ∀ b ≥ N, ∃ ℓ : ℕ, (height p b + 1)^4 ≤ b^ℓ ∧
      16*ℓ ≤ b ∧ 16*(ℓ:ℝ) ≤ lam*b := by
  obtain ⟨_,_,_,h⟩ := choose_blocks _ hc
  obtain ⟨N,hN⟩ := h (min (1/16) (lam/16)) (by positivity)
  refine ⟨N+2,?_⟩
  intro b hb
  obtain ⟨_,l,_,_,hsize,hlog,_⟩ := hN b (by omega)
  have h1 := hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg b))
  have h2 := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg b))
  exact ⟨l,sufficient_length (by omega) hc hlog,by
    exact_mod_cast (show 16*(l:ℝ) ≤ b by linarith),by linarith⟩

theorem local_projected_sum (hp : 0 ≤ R)
    (h : ∀ n ∈ band b s, ‖projectedProduct p b n f‖ ≤ 4*R) :
    ‖∑ n ∈ band b s, projectedProduct p b n f‖ ≤ 4*(R * (A b).card) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul]
  have size : (band b s).card ≤ (A b).card := card_filter_le _ _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr size)
    (by positivity : 0 ≤ 4*R)).trans_eq (by ring)

end Niceness.Audit.Circle
