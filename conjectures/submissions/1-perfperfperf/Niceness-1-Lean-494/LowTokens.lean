import TokenKernel
import Exterior

/-!
# Splitting the actual inventory by token signs

The word weights here are exactly the products of falling factorials from
`Joint.assignments`. All operations apply to arbitrary subinventories, so
one can reserve tokens used by the high ends before testing the low ends.
-/

noncomputable section
namespace Niceness.Audit.Low
open Finset Completion
variable {b : ℕ}

def counts (b : ℕ) (w : List ℕ) (i : Fin b) : ℕ := w.count i.val

def weight (ν : Fin b → ℕ) (w : List ℕ) : ℝ := Z ν (counts b w)

def size (ν : Fin b → ℕ) : ℕ := ∑ i, ν i

theorem weight_perm (ν : Fin b → ℕ) {u v : List ℕ} (h : u.Perm v) :
    weight ν u = weight ν v := by
  have e : counts b u = counts b v := funext fun i => h.count_eq i.val
  rw [weight, weight, e]

theorem weight_bounds {ν : Fin b → ℕ} (hν : D ν ≤ 4) (w : List ℕ) :
    0 ≤ weight ν w ∧ weight ν w ≤ 4 := by
  unfold weight
  exact ⟨by positivity, by exact_mod_cast (Z_le_D ν (counts b w)).trans hν⟩

theorem D_mono {μ ν : Fin b → ℕ} (h : μ ≤ ν) : D μ ≤ D ν :=
  Finset.prod_le_prod (fun i _ => Nat.factorial_le (h i))

theorem size_sub {ν : Fin b → ℕ} {w : List ℕ}
    (hw : ∀ d ∈ w, d < b) (h : counts b w ≤ ν) :
    size (ν - counts b w) = size ν - w.length := by
  have he : size (ν - counts b w) + w.length = size ν := by
    rw [← Joint.list_total w hw, size, size, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)
  omega

theorem fits {ν : Fin b → ℕ} {w : List ℕ} (h : weight ν w ≠ 0) :
    counts b w ≤ ν := by
  intro i
  by_contra! hi
  exact h (by rw [weight, Z, prod_eq_zero (mem_univ i) (Nat.descFactorial_of_lt hi),
    Nat.cast_zero])

theorem weight_append (ν : Fin b → ℕ) (u v : List ℕ) :
    weight ν (u ++ v) = weight ν u * weight (ν - counts b u) v := by
  unfold weight Z
  rw [← Nat.cast_mul, ← prod_mul_distrib]
  apply congrArg Nat.cast
  refine prod_congr rfl fun i _ => ?_
  simp only [counts, List.count_append, Pi.sub_apply]
  have h := Nat.descFactorial_mul_descFactorial (n := ν i) (k := u.count i.val)
    (m := u.count i.val + v.count i.val) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left, mul_comm] at h
  exact h.symm

theorem weight_single (ν : Fin b → ℕ) (i : Fin b) : weight ν [i.val] = ν i := by
  unfold weight Z
  rw [prod_eq_single i]
  · simp [counts]
  · intro j _ hj
    simp [counts, Ne.symm hj, Fin.val_inj]
  · simp

theorem add_digit (ν : Fin b → ℕ) (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    (∑ x ∈ range b, weight ν (w ++ [x])) = weight ν w * ↑(size ν - w.length) := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => weight ν (w ++ [x]))]
  simp only [weight_append, weight_single, ← mul_sum, ← Nat.cast_sum]
  by_cases h : weight ν w = 0
  · simp [h]
  · rw [← size_sub hw (fits h)]
    rfl

/-- Uniform replacement of the final pair in one block. -/
theorem add_pair (ν : Fin b → ℕ) (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    (∑ x ∈ range b, ∑ y ∈ range b, weight ν (w ++ [x,y])) =
      weight ν w * ↑((size ν - w.length).descFactorial 2) := by
  have step : ∀ x ∈ range b, (∑ y ∈ range b, weight ν (w ++ [x,y])) =
      weight ν (w ++ [x]) * ↑(size ν - (w.length+1)) := by
    intro x hx
    have h : ∀ d ∈ w ++ [x], d < b := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hw _ h
      · rw [List.mem_singleton.mp h]
        exact mem_range.mp hx
    simpa using add_digit ν _ h
  rw [sum_congr rfl step, ← sum_mul, add_digit ν w hw, Nat.descFactorial_succ]
  simp only [Nat.descFactorial_one, Nat.cast_mul, Nat.sub_sub]
  ring

/-- The labels carried by the positive signs, with each copy counted. -/
def portion (ν : Fin b → ℕ) (P : Finset (Tokens ν)) : Fin b → ℕ :=
  freq (fun t : P => label ν t.val)

theorem portion_le (ν : Fin b → ℕ) (P : Finset (Tokens ν)) :
    portion ν P ≤ ν := by
  intro i
  have h : portion ν P i ≤ freq (label ν) i := by
    let e : {t : P // label ν t.val = i} → {t : Tokens ν // label ν t = i} :=
      fun x => ⟨x.val.val,x.property⟩
    apply Fintype.card_le_of_injective e
    intro a c hac
    have hv := congrArg (fun t : {t : Tokens ν // label ν t = i} => t.val) hac
    exact Subtype.ext (Subtype.ext hv)
  rw [freq_label] at h
  exact h

private def restricted {T : Type} [Fintype T] [DecidableEq T] {r : ℕ}
    (lab : T → Fin b) (w : Fin r → Fin b) (P : Finset T) :
    {e : Fin r ↪ T // Exterior.used e ⊆ P ∧ lab ∘ e = w} ≃
      Injections (fun t : P => lab t.val) w where
  toFun e := ⟨⟨fun i => ⟨e.val i, e.property.1 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)⟩,
    fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩,e.property.2⟩
  invFun e := ⟨e.val.trans (Function.Embedding.subtype (· ∈ P)), by
    constructor
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact (e.val i).property
    · exact e.property⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private theorem pos_count {r : ℕ} (ν : Fin b → ℕ) (w : Fin r → Fin b)
    (P : Finset (Tokens ν)) :
    Exterior.pos (Exterior.matching (label ν) w) P = Z (portion ν P) (freq w) := by
  unfold Exterior.pos Exterior.matching portion
  rw [← card_injections (fun t : P => label ν t.val) w, ← Nat.card_congr (restricted (label ν) w P),
      Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp_all

private theorem realize {w : List ℕ} (hw : ∀ d ∈ w, d < b) :
    ∃ f : Fin w.length → Fin b, freq f = counts b w := by
  let T := Tokens (counts b w)
  have hT : Fintype.card T = w.length := by
    rw [← sum_freq (label (counts b w)), freq_label]
    exact Joint.list_total w hw
  let e : Fin w.length ≃ T := (Fintype.equivFinOfCardEq hT).symm
  refine ⟨label (counts b w) ∘ e, funext fun i => ?_⟩
  have h := Fintype.sum_equiv e
    (fun j => if label (counts b w) (e j) = i then 1 else 0)
    (fun j => if label (counts b w) j = i then 1 else 0) (fun _ => rfl)
  rw [Joint.freq_sum, ← congrFun (freq_label (counts b w)) i, Joint.freq_sum]
  exact h

/-- Each assignment of the concatenation prescribes exactly one sign
for each position. Repeated labels can use tokens of opposite signs. -/
theorem sign_identity (ν : Fin b → ℕ) {u v : List ℕ}
    (hu : ∀ d ∈ u, d < b) (hv : ∀ d ∈ v, d < b) :
    (∑ P : Finset (Tokens ν), weight (portion ν P) u * weight (portion ν Pᶜ) v) /
      Fintype.card (Finset (Tokens ν)) = weight ν (u ++ v) / (2:ℝ)^(u.length+v.length) := by
  obtain ⟨f,hf⟩ := realize hu
  obtain ⟨g,hg⟩ := realize hv
  have hfreq : freq (Sum.elim f g) = counts b (u++v) := by
    funext i
    rw [Joint.freq_sum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, counts,List.count_append]
    exact congrArg₂ Nat.add ((Joint.freq_sum f i).symm.trans (congrFun hf i))
      ((Joint.freq_sum g i).symm.trans (congrFun hg i))
  have hn (P : Finset (Tokens ν)) : Exterior.neg (Exterior.matching (label ν) g) P =
      Exterior.pos (Exterior.matching (label ν) g) Pᶜ := by
    unfold Exterior.neg Exterior.pos
    exact sum_congr rfl fun e _ => by
      have he : P ⊆ (Exterior.used e)ᶜ ↔ Exterior.used e ⊆ Pᶜ :=
        le_compl_iff_disjoint_right.trans (disjoint_comm.trans le_compl_iff_disjoint_right.symm)
      simp only [he]
  have h := Exterior.matching_signs (label ν) f g
  have hcard : #{e : (Fin u.length ⊕ Fin v.length) ↪ Tokens ν |
      label ν ∘ e = Sum.elim f g} = Z ν (counts b (u++v)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (card_injections (label ν) (Sum.elim f g)).trans (by rw [freq_label,hfreq])
  simp only [hn,pos_count,hf,hg,hcard] at h
  exact h

end Niceness.Audit.Low
