import PermMany

/-!
# Far common masks in the projection

A fixed positive fraction of the two cores retains the common mask after
discarding the reserved places and all exceptional positions. Every such
factor has a strict loss from the distance to phased real characters.
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint Joint.Perm

variable {p : Params} {b n ℓ : ℕ} {ζ : ℝ} {u : Fin b → ℂ} {f : Masks b}

theorem projected_far (hf : b ∈ powTwoFamily) (hb : 100 ≤ b)
    (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20) (hn : n ∈ A b)
    (hℓ : (height p b + 1)^4 ≤ b^ℓ) (hfit : 16*ℓ ≤ b)
    (hu : Contour.Bounded u) (hfar : Far u ζ) (h : ∀ i, Contour.Bounded (f i))
    (T : Finset (Fin b)) (ht : 8*T.card ≤ b) (he : ∀ i ∉ T, f i = u) :
    ‖projectedProduct p b n f‖ ≤ 4 * exp (-(ζ^2/16)*b) := by
  have hl : Valid b n := ((mem_sieveRoots (by omega : 2 ≤ b) (by decide : 0 < 2+3)).mp hn).1
  have hr := has_room h0 h1 hf hn
  obtain ⟨w₂,w₃,core⟩ := long_cores hf hb hn h0 h1
  let S := Tᶜ
  have eq := inner_count hl hr S
  have size : S.card = b-T.card := by rw [show S = Tᶜ by rfl,card_compl,Fintype.card_fin]
  have ext : (S \ slots (address hl hr)).card ≤ b - Fintype.card (Positions p b n) := by
    have sub : S \ slots (address hl hr) ⊆ (slots (address hl hr))ᶜ :=
      fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
    have hle := card_le_card sub
    rwa [card_compl, Fintype.card_fin,slots,card_map,card_univ] at hle
  have sz := (slots (address hl hr)).card_le_univ
  rw [slots,card_map,card_univ,Fintype.card_fin] at sz
  let k := (innerSlots hl hr S).card - 4*ℓ
  have hk : (b:ℝ) ≤ 8*(k:ℝ) := by exact_mod_cast (by unfold k; omega : b ≤ 8*k)
  have hw (i : Fin b) (hi : i ∈ S) : Weak (f i) (exp (-(ζ^2/2))) := by
    rw [he i (mem_compl.mp hi)]
    intro x
    apply (far_fourier hu hfar x).trans
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-(ζ^2/2))]) (Nat.cast_nonneg _)
  have lo : exp (-(ζ^2/2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine (inside_bound hl hr hf (by omega) hℓ (by omega) (by omega) h
    (exp_pos _).le lo S hw).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change exp (-(ζ^2/2))^k ≤ _
  rw [← exp_nat_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ζ)]

theorem far_of_actual (hc : 1 ≤ p.C₀) (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    (h : ActualFar) : FarEstimate p := by
  intro ζ hz
  obtain ⟨ρ,c,hρ,hc',N,hN⟩ := h ζ hz
  let r := min c (ζ^2/16)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨M,hM⟩ := reserve_size hc (lam := 1) (by norm_num)
  obtain ⟨L,hL⟩ := exists_nat_gt (20/r)
  refine ⟨min ρ (1/8),r/2,by positivity,by positivity,N+M+L+100,?_⟩
  intro b hf hb u hu hfar f hbound T hT hex
  obtain ⟨l,hℓ,hfit,_⟩ := hM b (by omega)
  have hρ' : (T.card:ℝ) ≤ ρ*b := hT.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hsize : 8*T.card ≤ b := by
    have h' := hT.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    exact_mod_cast (show 8*(T.card:ℝ) ≤ b by linarith)
  have hA (s : ℕ) : ‖bandSum b s f‖ ≤ exp (-r*b)*(A b).card := by
    apply (hN b hf (by omega) s u hu hfar f hbound T hρ' hex).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (Nat.cast_nonneg _))
  have hP (s : ℕ) : ‖∑ n ∈ band b s, projectedProduct p b n f‖ ≤ 4*(exp (-r*b)*(A b).card) := by
    apply local_projected_sum (exp_pos _).le
    intro n hn
    apply (projected_far hf (by omega) h0 h1 (mem_filter.mp hn).1 hℓ hfit hu hfar
      hbound T hsize hex).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
      (Nat.cast_nonneg _))
  apply (functional_bound hf (exp_pos _).le hA hP).trans
  have lower : 20 ≤ (b:ℝ)*r :=
    (div_le_iff₀ hr).mp (hL.le.trans (by exact_mod_cast (show L ≤ b by omega)))
  have ten : 10 ≤ exp (r/2*b) := by linarith [add_one_le_exp (r/2*b)]
  refine (mul_le_mul_of_nonneg_right ten (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- The projection adds no further hypotheses for the far and many-small
estimates. Only product bounds for the unprojected words and the sparse
comparison are needed. -/
theorem discrepancy_of_original (hc : 1 ≤ p.C₀) (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : SparseEstimate p ρ)
    (hf : ActualFar) (hm : ActualMany) : Joint.Discrepancy p :=
  discrepancy_of_character h0 h1 hρ hs (far_of_actual hc h0 h1 hf) (many_of_actual hc h0 h1 hm)

end Niceness.Audit.Circle

#print axioms Niceness.Audit.Circle.absolute_masks
#print axioms Niceness.Audit.Circle.many_inside
#print axioms Niceness.Audit.Circle.exterior_bound
#print axioms Niceness.Audit.Circle.projected_far
#print axioms Niceness.Audit.Circle.discrepancy_of_original
