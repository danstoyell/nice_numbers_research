import PermAlphabet

/-!
# Cancellation for distinguishable residual tokens

The Fourier estimates below concern the exact rows in FrequencySum. A missing
token costs one in Fourier norm and the two partner changes cost at most four in
total. The estimates hold even if two copies of a repeated digit both survive.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

variable {b : ℕ}

def digitChar (R : Fin b → ℕ) (x : ℝ) (d : Completion.Tokens R) : ℂ :=
  wave (-(x*d.1.val))

theorem digitChar_norm (R : Fin b → ℕ) (x : ℝ) (d : Completion.Tokens R) :
    ‖digitChar R x d‖ = 1 := wave_norm _

theorem digitChar_mod (R : Fin b → ℕ) {x y : ℝ} (z : ℤ) (h : x-y = z) :
    digitChar R x = digitChar R y := by
  have he : wave (-x) = wave (-y) := wave_mod (-z) (by push_cast; linarith)
  funext d
  simp only [digitChar, ← neg_mul, wave_nat, he]

theorem sum_digitChar (R : Fin b → ℕ) (x : ℝ) :
    (∑ d, digitChar R x d) = ∑ i : Fin b, (R i : ℂ) * wave (-x * i.val) := by
  rw [Fintype.sum_sigma]
  simp only [digitChar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, neg_mul]

private theorem bumped (a : ℕ) :
    (∑ i : Fin b, if i.val = a then (2:ℝ) else 0) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = a then (2:ℝ) else 0)]
  simp only [sum_ite_eq']
  split <;> norm_num

theorem variation (t : Target b) (R : Fin b → ℕ)
    (hs : ∀ d, R d ≤ inventory b t d) :
    (∑ i, |(R i:ℝ) - 1|) ≤ b - (Fintype.card (Completion.Tokens R):ℝ) + 4 := by
  have sum : (∑ i, (1 - (R i:ℝ))) = b - (Fintype.card (Completion.Tokens R):ℝ) := by
    simp [sum_sub_distrib, Completion.Tokens, Fintype.card_sigma]
  rw [← sum]
  cases t with
  | none =>
    apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4))
    apply sum_le_sum
    intro i _
    have h : (R i:ℝ) ≤ 1 := by exact_mod_cast (show R i ≤ 1 from hs i)
    rw [abs_of_nonpos (by linarith : (R i:ℝ)-1 ≤ 0), neg_sub]
  | some u =>
    obtain ⟨⟨a,c⟩,hm⟩ := u
    have pt (i : Fin b) : |(R i:ℝ) - 1| ≤ (1 - (R i:ℝ)) +
        ((if i.val = 2*a then 2 else 0) + (if i.val = 2*c+1 then 2 else 0)) := by
      have h : R i ≤ qty a c i.val := hs i
      have hh : R i ≤ 1 ∨ (R i ≤ 2 ∧ (i.val = 2*a ∨ i.val = 2*c+1)) := by
        unfold qty at h
        split_ifs at h <;> omega
      rw [abs_le]
      rcases hh with hl|⟨hl,he⟩
      · have h' : (R i:ℝ) ≤ 1 := by exact_mod_cast hl
        split_ifs <;> constructor <;> linarith
      · have h' : (R i:ℝ) ≤ 2 := by exact_mod_cast hl
        rcases he with he|he <;> rw [ite_eq_left he] <;> split_ifs <;> constructor <;> linarith
    refine (sum_le_sum fun i _ => pt i).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    linarith [bumped (b := b) (2*a), bumped (b := b) (2*c+1)]

/-- Robustness under the actual two inventory changes and all exterior removals. -/
theorem population (t : Target b) (R : Fin b → ℕ) (hs : ∀ d, R d ≤ inventory b t d)
    (x : ℝ) :
    ‖∑ d, digitChar R x d‖ ≤ ‖alphabet b (-x)‖ +
      (b - (Fintype.card (Completion.Tokens R):ℝ) + 4) := by
  have h' : ‖(∑ d, digitChar R x d) - alphabet b (-x)‖ ≤
      b - (Fintype.card (Completion.Tokens R):ℝ) + 4 := by
    rw [sum_digitChar, alphabet, ← Fin.sum_univ_eq_sum_range (fun i => wave (-x * i)),
      ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (variation t R hs))
    intro i _
    rw [← sub_one_mul, norm_mul, wave_norm, mul_one,
      ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have key := norm_add_le ((∑ d, digitChar R x d) - alphabet b (-x)) (alphabet b (-x))
  rw [sub_add_cancel] at key
  linarith

variable {p : Params} {n : ℕ} {t : Target b} {r : FreqPair}

theorem tone_norm (p : Params) (b n : ℕ) (t : Target b) (r : FreqPair)
    (i : Positions p b n) (d : Completion.Tokens (residual p b n t)) :
    ‖tone p b n t r i d‖ = 1 := wave_norm _

theorem tone_div (i j : Positions p b n) (d : Completion.Tokens (residual p b n t)) :
    tone p b n t r i d / tone p b n t r j d =
      digitChar (residual p b n t)
        (phaseAt (p := p) (b := b) (n := n) r i - phaseAt (p := p) (b := b) (n := n) r j) d := by
  unfold tone digitChar
  rw [← wave_sub]
  congr 1
  ring

abbrev angle (p : Params) (b n : ℕ) (r : FreqPair) : Positions p b n → ℝ :=
  phaseAt (p := p) (b := b) (n := n) r

theorem residual_mean (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (x : ℝ) :
    ‖∑ d, digitChar (residual p b n t) x d‖ ≤
      ‖alphabet b (-x)‖ + (exteriorSize p b + (4:ℝ)) := by
  have h := population t (residual p b n t) (fun d => Nat.sub_le _ _) x
  rw [residual_card hb he hn hr hz, (size_facts p hb he hn hr t).2] at h
  have u : (b:ℝ) ≤ ((b-exteriorSize p b:ℕ):ℝ) + exteriorSize p b := by
    exact_mod_cast (by omega : b ≤ b - exteriorSize p b + exteriorSize p b)
  linarith

/-- A fixed separation costs a definite factor on every transposed pair. -/
theorem good_pair (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t)
    {E : Finset (Positions p b n)}
    (hsmall : 1000 * (exteriorSize p b + E.card + 4) ≤ b)
    {i j : Positions p b n}
    (hgap : ∀ z : ℤ, 1 / 10 ≤ |angle p b n r i - angle p b n r j - z| * b) :
    Good (tone p b n t r) E {i,j} i (9999/10000) := by
  have hne : i ≠ j := by
    intro eq
    have key := hgap 0
    norm_num [eq] at key
  let x := angle p b n r i - angle p b n r j
  refine ⟨mem_insert_self _ _, digitChar (residual p b n t) x, 999/1000, 9999/10000,
    0, digitChar_norm _ _, ?_, ?_, by norm_num, by norm_num, ?_, by norm_num⟩
  · intro l hl hli d
    have hl' := (mem_insert.mp hl).resolve_left hli
    rw [mem_singleton.mp hl', tone_div, show phaseAt (p:=p) (b:=b) (n:=n) r i -
        phaseAt (p:=p) (b:=b) (n:=n) r j = x from rfl, sub_self, norm_zero]
  · have gap : ‖alphabet b (-x)‖ ≤ 199/200 * b := by
      rw [alphabet_mod b (y := -(x - round x)) (-round x) (by push_cast; ring)]
      apply alphabet_gap he
      · rw [abs_neg]; exact abs_sub_round _
      · rw [abs_neg]; exact hgap _
    have hc : b ≤ Eᶜ.card + E.card + exteriorSize p b := by
      rw [card_compl, (size_facts p hb he hn hr t).2]
      omega
    have hc' : (b:ℝ) ≤ Eᶜ.card + (E.card:ℝ) + exteriorSize p b := by exact_mod_cast hc
    have hs' : 1000 * ((exteriorSize p b:ℝ) + E.card + 4) ≤ b := by exact_mod_cast hsmall
    linarith [residual_mean hb he hn hr hz x]
  · rw [card_pair hne]
    norm_num

variable {ι : Type*}

theorem union_bound (I : Finset ι) {P : Type*} [DecidableEq P] (G : ι → Finset P)
    (m : ℕ) (hg : ∀ k ∈ I, (G k).card ≤ m) : (I.biUnion G).card ≤ m * I.card := by
  refine card_biUnion_le.trans ?_
  simpa only [smul_eq_mul, mul_comm I.card] using
    sum_le_card_nsmul I (fun k => (G k).card) m hg

/-- Any reserved positions may carry a complex weight, including the product
of the Fourier transforms of several reserved blocks. -/
theorem weighted_pairs (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair)
    (I : Finset ι) (a c : ι → Positions p b n)
    (hd : ∀ k ∈ I, ∀ l ∈ I, k ≠ l →
      Disjoint ({a k,c k} : Finset (Positions p b n)) {a l,c l})
    (hgap : ∀ k ∈ I, ∀ z : ℤ, 1 / 10 ≤ |angle p b n r (a k) - angle p b n r (c k) - z| * b)
    (B : Finset (Positions p b n)) (hB : ∀ k ∈ I, Disjoint ({a k,c k} : Finset _) B)
    (hsmall : 1000 * (exteriorSize p b + (B.card + 2*I.card) + 4) ≤ b)
    {Z : Orders p b n t → ℂ} (hZ : Depends B Z) :
    ‖∑ e : Orders p b n t, (∏ i, tone p b n t r i (e i)) * Z e‖ ≤
      (9999/10000:ℝ)^I.card * ∑ e, ‖Z e‖ := by
  let G := fun k => ({a k,c k} : Finset (Positions p b n))
  let E := B ∪ I.biUnion G
  have he' : E.card ≤ B.card + 2*I.card := by
    apply (card_union_le B (I.biUnion G)).trans
    apply Nat.add_le_add_left
    apply union_bound I G
    intro k _
    exact (card_insert_le _ _).trans_eq (by rw [card_singleton])
  have hs : 1000 * (exteriorSize p b + E.card + 4) ≤ b := by omega
  have hfree : Eᶜ.Nonempty := by
    rw [← card_pos, card_compl, (size_facts p hb he hn hr t).2]
    omega
  apply groups (tone_norm p b n t r) (residual_card hb he hn hr hz).symm
    (by norm_num) hfree I G a _ hd _ (subset_union_left (s₂ := I.biUnion G)) hB hZ
  · exact fun k hk => (subset_biUnion_of_mem G hk).trans subset_union_right
  · exact fun k hk => good_pair hb he hn hr hz hs (hgap k hk)

/-- Direct decay for the original, unnormalized permutation sum. -/
theorem pairs (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair)
    (I : Finset ι) (a c : ι → Positions p b n)
    (hd : ∀ k ∈ I, ∀ l ∈ I, k ≠ l →
      Disjoint ({a k,c k} : Finset (Positions p b n)) {a l,c l})
    (hgap : ∀ k ∈ I, ∀ z : ℤ, 1 / 10 ≤ |angle p b n r (a k) - angle p b n r (c k) - z| * b)
    (hsmall : 1000 * (exteriorSize p b + 2*I.card + 4) ≤ b) :
    ‖fourierSum p b n t r‖ ≤ (9999/10000:ℝ)^I.card * Fintype.card (Orders p b n t) := by
  have ans := weighted_pairs hb he hn hr hz r I a c hd hgap ∅
    (fun _ _ => disjoint_empty_right _) (by simpa only [card_empty, zero_add] using hsmall)
    (Z := fun _ => 1) (fun _ _ _ => rfl)
  simpa only [fourierSum, mul_one, norm_one, sum_const, card_univ, nsmul_eq_mul] using ans

end Niceness.Audit.Joint.Perm
