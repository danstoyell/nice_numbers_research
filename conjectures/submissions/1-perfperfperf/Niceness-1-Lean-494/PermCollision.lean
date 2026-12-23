import PermReserve

/-!
# Two-word reserve blocks and collision mass

A reserve contains one segment of length l in each word. It has (2l)! orders.
Encoding preserves leading zeros, so the only collisions come from copies of
the same label. Their multiplicity is at most the full inventory factor four.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

abbrev Twin (l : ℕ) := Fin l ⊕ Fin l
abbrev Readings (b l : ℕ) := Fin (b^l) × Fin (b^l)

def unpackTwin (b l : ℕ) : Readings b l ≃ (Twin l → Fin b) :=
  (Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

variable {b l : ℕ}

def encode (d : Twin l → Fin b) (σ : Equiv.Perm (Twin l)) : Readings b l :=
  (unpackTwin b l).symm (fun j => d (σ j))

def copies (d : Twin l → Fin b) (y : Readings b l) : ℕ :=
  Fintype.card {σ // encode d σ = y}

theorem twin_card (l : ℕ) : Fintype.card (Twin l) = 2*l := by
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

theorem sum_copies (d : Twin l → Fin b) : ∑ y, copies d y = (2*l).factorial := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (encode d))
  rw [Fintype.card_sigma, Fintype.card_perm, twin_card] at h
  exact h

theorem copies_le (d : Twin l → Fin b) (y : Readings b l) :
    copies d y ≤ Completion.D (Completion.freq d) := by
  let w := unpackTwin b l y
  let f : {σ // encode d σ = y} → Completion.Injections d w :=
    fun σ => ⟨σ.val.toEmbedding, by
      change (fun j => d (σ.val j)) = unpackTwin b l y
      simpa only [encode, Equiv.apply_symm_apply] using congrArg (unpackTwin b l) σ.property⟩
  have hf : Function.Injective f := by
    intro a c eq
    apply Subtype.ext
    ext i
    exact congrArg (fun z : Completion.Injections d w => z.val i) eq
  have h := Fintype.card_le_of_injective _ hf
  rw [← Nat.card_eq_fintype_card (α := Completion.Injections d w),
    Completion.full_injections d w rfl] at h
  exact h.trans (by split <;> simp)

theorem copies_energy (d : Twin l → Fin b) (h : Completion.D (Completion.freq d) ≤ 4) :
    (∑ y, ‖(copies d y:ℂ)‖^2) ≤ 4 * ((2*l).factorial:ℝ) := by
  rw [← sum_copies d, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro y _
  rw [Complex.norm_natCast, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (copies_le d y).trans h) (by positivity)

variable {p : Params} {n : ℕ} {t : Target b}

def labels (u : Twin l ↪ Positions p b n) (e : Orders p b n t) (j : Twin l) : Fin b :=
  (e (u j)).1

theorem labels_le (u : Twin l ↪ Positions p b n) (e : Orders p b n t) (z : Fin b) :
    Completion.freq (labels u e) z ≤ inventory b t z := by
  let d := Completion.label (residual p b n t)
  let f : {j // labels u e j = z} → {a // d a = z} := fun j => ⟨e (u j.val),j.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (u.injective (e.injective (congrArg Subtype.val he)))
  have h : Completion.freq (labels u e) z ≤ Completion.freq d z := Fintype.card_le_of_injective _ hf
  unfold d at h
  rw [Completion.freq_label] at h
  exact h.trans (Nat.sub_le _ _)

theorem labels_multiplicity (u : Twin l ↪ Positions p b n) (e : Orders p b n t) :
    Completion.D (Completion.freq (labels u e)) ≤ 4 := by
  have h : Completion.D (inventory b t) ≤ 4 := by
    have h' : (Completion.D (inventory b t):ℝ) ≤ 4 := by
      rw [multiplicity]
      cases t <;> norm_num [factor]
    exact_mod_cast h'
  apply le_trans _ h
  exact prod_le_prod (fun i _ => Nat.factorial_le (labels_le u e i))

def segment {s : ℕ} (h₂ : s+l ≤ width p b n 2) (h₃ : s+l ≤ width p b n 3) :
    Twin l ↪ Positions p b n where
  toFun := Sum.elim (fun i => Sum.inl ⟨s+i.val,by omega⟩)
                     (fun i => Sum.inr ⟨s+i.val,by omega⟩)
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all [Fin.ext_iff]

theorem segment_inl {s : ℕ}
    (h₂ : s+l ≤ width p b n 2) (h₃ : s+l ≤ width p b n 3) (i : Fin l) :
    segment h₂ h₃ (Sum.inl i) = Sum.inl ⟨s+i.val, by omega⟩ := rfl

theorem segment_inr {s : ℕ}
    (h₂ : s+l ≤ width p b n 2) (h₃ : s+l ≤ width p b n 3) (i : Fin l) :
    segment h₂ h₃ (Sum.inr i) = Sum.inr ⟨s+i.val, by omega⟩ := rfl

theorem segment_disjoint {s s' : ℕ}
    (h₂ : s+l ≤ width p b n 2) (h₃ : s+l ≤ width p b n 3)
    (k₂ : s'+l ≤ width p b n 2) (k₃ : s'+l ≤ width p b n 3) (h : s+l ≤ s') :
    Disjoint (slots (segment h₂ h₃)) (slots (segment k₂ k₃)) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨c,_,he⟩ := mem_map.mp hx'
  cases a <;> cases c <;> simp only [segment_inl, segment_inr, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at he <;> omega

def readWave (b l s : ℕ) (r : FreqPair) (y : Readings b l) : ℂ :=
  wave (-(freq r.1 * (b:ℝ)^s * y.1.val + freq r.2 * (b:ℝ)^s * y.2.val))

theorem segment_product {s : ℕ}
    (h₂ : s+l ≤ width p b n 2) (h₃ : s+l ≤ width p b n 3)
    (r : FreqPair) (e : Orders p b n t) (σ : Equiv.Perm (Twin l)) :
    (∏ j, tone p b n t r (segment h₂ h₃ j) (e (segment h₂ h₃ (σ j)))) =
      readWave b l s r (encode (labels (segment h₂ h₃) e) σ) := by
  unfold tone readWave
  rw [← wave_sum, sum_neg_distrib, Fintype.sum_sum_type]
  congr 2
  simp only [phaseAt, segment_inl, segment_inr, Sum.elim_inl, Sum.elim_inr,
    encode, labels, unpackTwin, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd, finFunctionFinEquiv_apply, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> rw [pow_add] <;> ring

theorem block_expansion {s : ℕ}
    (h₂ : s+l ≤ width p b n 2) (h₃ : s+l ≤ width p b n 3)
    (r : FreqPair) (e : Orders p b n t) :
    blockSum (tone p b n t r) (segment h₂ h₃) e =
      ∑ y : Readings b l, (copies (labels (segment h₂ h₃) e) y:ℂ) * readWave b l s r y := by
  let d := labels (segment h₂ h₃) e
  unfold blockSum
  simp only [segment_product]
  rw [← Fintype.sum_fiberwise (encode d)]
  apply sum_congr rfl
  intro y _
  have h (σ : {σ // encode d σ = y}) :
      readWave b l s r (encode d σ.val) = readWave b l s r y :=
    congrArg (readWave b l s r) σ.property
  change (∑ σ : {σ // encode d σ = y}, readWave b l s r (encode d σ.val)) = _
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  rfl

end Niceness.Audit.Joint.Perm
