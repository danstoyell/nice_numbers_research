import PermTokens

/-!
# Sparse marks and disjoint auxiliary positions

The sample at each pivot consists of that pivot and r other slots. The auxiliary
errors cost only a single transposition. No accumulation over r is needed.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

theorem allocate {P : Type*} [DecidableEq P] (I S : Finset P) (m : ℕ)
    (hd : Disjoint I S) (hs : I.card*m ≤ S.card) :
    ∃ G : ↥I → Finset P, (∀ i, i.val ∈ G i) ∧ (∀ i, (G i).card = m+1) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧ (∀ i, ∀ j ∈ G i, j ≠ i.val → j ∈ S) := by
  have hcard : Fintype.card (↥I × Fin m) ≤ S.card := by simpa using hs
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  let T := fun i : ↥I => (univ : Finset (Fin m)).image (fun j => f (i,j))
  have hT (i : ↥I) : T i ⊆ S := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hf ⟨(i,j),rfl⟩
  have miss (i j : ↥I) : i.val ∉ T j := fun h => disjoint_left.mp hd i.property (hT j h)
  refine ⟨fun i => insert i.val (T i), fun _ => mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro i
    rw [card_insert_of_notMem (miss i i), show (T i).card = m from ?_]
    unfold T
    rw [card_image_of_injective _ (fun j k he => (Prod.mk.inj (f.injective he)).2),
      card_univ, Fintype.card_fin]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hx with hi|hi <;> rcases mem_insert.mp hy with hj|hj
    · exact hij (Subtype.ext (hi.symm.trans hj))
    · subst x; exact miss i j hj
    · subst x; exact miss j i hi
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨c,_,he⟩ := mem_image.mp hj
      exact hij (Prod.mk.inj (f.injective he.symm)).1
  · exact fun i j hj hn => hT i ((mem_insert.mp hj).resolve_left hn)

/-- A pivot has a large centered residue, or its successor is near zero. -/
def Mark (b : ℕ) (q δ x : ℝ) : Prop :=
  ∃ z : ℤ, let y := x - q - z;
              |y| ≤ 1/2 ∧ 1/2 ≤ |y| * b ∧
              (1 ≤ δ * (|y| * b) ∨ ∃ a : ℤ, |y*b-a| ≤ δ)

/-- A slot whose phase is very close to the common reference. -/
def Auxiliary (b : ℕ) (q δ x : ℝ) : Prop := ∃ z : ℤ, |x-q-z| * b ≤ δ

variable {p : Params} {b n : ℕ} {t : Target b} {r : FreqPair} {δ q : ℝ}

theorem mark_mean (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (hp : 0 < δ) {x : ℝ} (h : Mark b q δ x) :
    ‖∑ d, digitChar (residual p b n t) (x-q) d‖ ≤ 4 * δ * b + (exteriorSize p b + (4:ℝ)) := by
  obtain ⟨z,h⟩ := h
  let y := x - q - z
  rw [digitChar_mod _ z (show x-q-y = z by unfold y; ring)]
  apply (residual_mean hb he hn hr hz y).trans
  apply add_le_add_left
  apply alphabet_mark hp
  · rw [abs_neg]; exact h.1
  · rw [abs_neg]; exact h.2.1
  · rw [abs_neg]
    rcases h.2.2 with hl|⟨a,ha⟩
    · exact Or.inl hl
    · right
      refine ⟨-a, ?_⟩
      rw [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
      exact ha

theorem aux_error {i j : Positions p b n} (h : Auxiliary b q δ (angle p b n r j))
    (d : Completion.Tokens (residual p b n t)) :
    ‖tone p b n t r i d / tone p b n t r j d -
      digitChar (residual p b n t) (angle p b n r i - q) d‖ ≤ 8*δ := by
  obtain ⟨z,hz⟩ := h
  rw [tone_div]
  let x := angle p b n r i - angle p b n r j
  rw [digitChar_mod _ (-z) (show x - (x+z) = ((-z:ℤ):ℝ) by push_cast; ring)]
  unfold digitChar
  apply (wave_close _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have eq : -((x+z)*d.fst.val) - -((angle p b n r i-q)*d.fst.val) =
      (angle p b n r j - q - z) * d.fst.val := by unfold x; ring
  rw [eq, abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d.fst.isLt.le) (abs_nonneg _)).trans hz

theorem sparse_size (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (E : Finset (Positions p b n)) (hd : δ ≤ 1/2)
    (hsmall : (exteriorSize p b:ℝ) + E.card + 4 ≤ δ * b) :
    (b:ℝ) ≤ 2 * Eᶜ.card ∧ Eᶜ.Nonempty := by
  have hc : b ≤ Eᶜ.card + E.card + exteriorSize p b := by
    rw [card_compl, (size_facts p hb he hn hr none).2]
    omega
  have hc' : (b:ℝ) ≤ Eᶜ.card + (E.card:ℝ) + exteriorSize p b := by exact_mod_cast hc
  have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : (b:ℝ) ≤ 2 * Eᶜ.card := by
    linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) b)]
  exact ⟨h, card_pos.mp (by exact_mod_cast (by linarith : (0:ℝ) < Eᶜ.card))⟩

theorem good_mark (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (hp : 0 < δ) (hd : δ ≤ 1/2)
    {E G : Finset (Positions p b n)} {i : Positions p b n}
    (hi : i ∈ G) (h : Mark b q δ (angle p b n r i))
    (ha : ∀ j ∈ G, j ≠ i → Auxiliary b q δ (angle p b n r j))
    (hg : 1 ≤ δ * G.card)
    (hsmall : (exteriorSize p b:ℝ) + E.card + 4 ≤ δ * b) :
    Good (tone p b n t r) E G i (4 * Real.sqrt δ + 16*δ) := by
  refine ⟨hi, digitChar (residual p b n t) (angle p b n r i-q), 10*δ,
    4*Real.sqrt δ, 8*δ, digitChar_norm _ _, ?_, ?_, by positivity, by positivity, ?_, by ring_nf; exact le_rfl⟩
  · exact fun j hj hji => aux_error (ha j hj hji)
  · have cap := (sparse_size hb he hn hr E hd hsmall).1
    linarith [mark_mean hb he hn hr hz hp h, mul_le_mul_of_nonneg_left cap hp.le]
  · rw [mul_pow, Real.sq_sqrt hp.le]
    nlinarith

/-- Sparse-frequency estimate with explicit costs for marks and auxiliaries. -/
theorem marks (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair) (hp : 0 < δ) (hd : δ ≤ 1/2)
    (I S : Finset (Positions p b n)) (m : ℕ) (hm : 1 ≤ δ * (m+1:ℕ))
    (hI : ∀ i ∈ I, Mark b q δ (angle p b n r i))
    (hS : ∀ j ∈ S, Auxiliary b q δ (angle p b n r j))
    (hdis : Disjoint I S) (hs : I.card * m ≤ S.card)
    (hsmall : (exteriorSize p b:ℝ) + ((m+1)*I.card:ℕ) + 4 ≤ δ * b) :
    ‖fourierSum p b n t r‖ ≤
      (4 * Real.sqrt δ + 16*δ)^I.card * Fintype.card (Orders p b n t) := by
  obtain ⟨G,hit,cardG,dis,aux⟩ := allocate I S m hdis hs
  let E := univ.biUnion G
  have cardE : E.card ≤ (m+1)*I.card := by
    simpa only [card_univ, Fintype.card_coe] using
      union_bound univ G (m+1) (fun i _ => (cardG i).le)
  have hsmall' : (exteriorSize p b:ℝ) + E.card + 4 ≤ δ * b := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr cardE]
  have free := (sparse_size hb he hn hr E hd hsmall').2
  have good (i : ↥I) (_ : i ∈ (univ : Finset ↥I)) :
      Good (tone p b n t r) E (G i) i.val (4*Real.sqrt δ + 16*δ) :=
    good_mark hb he hn hr hz hp hd (hit i) (hI _ i.property) (fun j hj hne => hS _ (aux _ j hj hne))
      (by rw [cardG]; exact hm) hsmall'
  have bound := unweighted (tone_norm p b n t r) (residual_card hb he hn hr hz).symm
    (by positivity : 0 ≤ 4*Real.sqrt δ + 16*δ) free univ G Subtype.val
    (fun i hi => subset_biUnion_of_mem G hi) (fun i _ j _ => dis i j) good
  rw [card_univ, Fintype.card_coe, (size_facts p hb he hn hr t).2] at bound
  rw [order_card hb he hn hr hz]
  exact bound

end Niceness.Audit.Joint.Perm
