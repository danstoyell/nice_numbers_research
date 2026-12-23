import PermSparse

/-!
# From two real phase progressions to the sparse estimate

Use residues centered by round. At the endpoint -1/2 we charge the place
even when the rounded symbol is zero, which makes both estimates uniform.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
open scoped Classical

variable {b : ℕ} {q δ : ℝ}

def offset (q x : ℝ) := x - q - round (x-q)

def Noise (b : ℕ) (q x : ℝ) : Prop := 1/2 ≤ |offset q x| * b

def Anchor (b : ℕ) (q δ x : ℝ) : Prop := Noise b q x ∧ Mark b q δ x

def Helper (b : ℕ) (q δ x : ℝ) : Prop := ¬ Noise b q x ∧ Auxiliary b q δ x

theorem recurrence (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a) (x : ℝ) :
    offset q (x*b) = offset q x * b - round (offset q x * b) := by
  obtain ⟨a,ha⟩ := hq
  have e : x*b-q = offset q x * b + (↑(a + round (x-q)*(b:ℤ) : ℤ) : ℝ) := by
    unfold offset
    push_cast
    rw [← ha]
    ring
  unfold offset
  rw [e, round_add_intCast]
  push_cast
  unfold offset
  ring

theorem helper_step (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a)
    (hd : 1 ≤ δ*b) {x : ℝ} (hx : ¬ Noise b q x) (hy : ¬ Noise b q (x*b)) :
    Helper b q δ x := by
  unfold Noise at hx hy
  have h : |offset q x*b| < 1/2 := by rw [abs_mul, Nat.abs_cast]; exact lt_of_not_ge hx
  have hz : round (offset q x*b) = 0 :=
    round_eq_zero_iff.mpr ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
  rw [recurrence hq, hz, Int.cast_zero, sub_zero, abs_mul, Nat.abs_cast] at hy
  refine ⟨hx, round (x-q), ?_⟩
  change |offset q x| * b ≤ δ
  have pos : 0 < (b:ℝ) := by
    by_contra! h0
    have : (b:ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    norm_num [this] at hd
  exact le_of_mul_le_mul_right (by linarith) pos

theorem anchor_step (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a)
    (hp : 0 < δ) (hd : δ ≤ 1/2) (hm : 1 ≤ δ^2*b)
    {x : ℝ} (hx : Noise b q x) (hn : ¬ Anchor b q δ x) :
    Anchor b q δ (x*b) := by
  have large : δ < |offset q (x*b)| := by
    by_contra! he
    apply hn
    refine ⟨hx,round (x-q),abs_sub_round _,hx,Or.inr ⟨round (offset q x*b),?_⟩⟩
    rw [recurrence hq] at he
    exact he
  have step : 1 ≤ δ * (|offset q (x*b)| * b) := by
    rw [← mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
  have noise : Noise b q (x*b) := by
    unfold Noise
    nlinarith [mul_nonneg (abs_nonneg (offset q (x*b))) (Nat.cast_nonneg (α := ℝ) b)]
  exact ⟨noise,round (x*b-q),abs_sub_round _,noise, Or.inl step⟩

private theorem charge (f g : ℕ → ℕ) (h : ∀ i, f i ≤ g i + g (i+1))
    (hu : ∀ i, g i ≤ 1) (m : ℕ) :
    (∑ i ∈ range m, f i) ≤ 2 * (∑ i ∈ range m, g i) + 1 := by
  have less := sum_le_sum (s := range m) (fun i _ => h i)
  rw [sum_add_distrib] at less
  have eq := sum_range_succ' g m
  rw [sum_range_succ] at eq
  have he := hu m
  omega

private theorem charge_word (b m : ℕ) (x : ℝ) (F G : ℝ → Prop)
    (h : ∀ y, F y → G y ∨ G (y*b)) :
    (∑ i : Fin m, if F (x*(b:ℝ)^i.val) then 1 else 0) ≤
      2 * (∑ i : Fin m, if G (x*(b:ℝ)^i.val) then 1 else 0) + 1 := by
  let f := fun i : ℕ => if F (x*(b:ℝ)^i) then 1 else 0
  let g := fun i : ℕ => if G (x*(b:ℝ)^i) then 1 else 0
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range g]
  apply charge
  · intro i
    unfold f g
    rw [pow_succ, ← mul_assoc]
    specialize h (x*(b:ℝ)^i)
    split_ifs <;> grind
  · intro i
    unfold g
    split <;> omega

variable {p : Params} {n : ℕ} {t : Target b} {r : FreqPair}

def phaseSet (p : Params) (b n : ℕ) (r : FreqPair) (F : ℝ → Prop) :=
  univ.filter (fun i => F (angle p b n r i))

theorem charge_both (p : Params) (b n : ℕ) (r : FreqPair)
    (F G : ℝ → Prop) (h : ∀ y, F y → G y ∨ G (y*b)) :
    (phaseSet p b n r F).card ≤ 2 * (phaseSet p b n r G).card + 2 := by
  have a := charge_word b (width p b n 2) (freq r.1) F G h
  have c := charge_word b (width p b n 3) (freq r.2) F G h
  rw [phaseSet, phaseSet, card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [angle, phaseAt, Sum.elim_inl, Sum.elim_inr]
  apply (add_le_add a c).trans_eq
  rw [add_add_add_comm, ← mul_add]; rfl

def count (p : Params) (b n : ℕ) (r : FreqPair) (q : ℝ) :=
  (phaseSet p b n r (Noise b q)).card

theorem sparse_selection (p : Params) (b n : ℕ) (r : FreqPair)
    (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a) (hp : 0 < δ) (hd : δ ≤ 1/2) (hm : 1 ≤ δ^2*b) :
    ∃ I S : Finset (Positions p b n), Disjoint I S ∧
      (∀ i ∈ I, Mark b q δ (angle p b n r i)) ∧
      (∀ j ∈ S, Auxiliary b q δ (angle p b n r j)) ∧
      I.card ≤ count p b n r q ∧ count p b n r q ≤ 2*I.card+2 ∧
      Fintype.card (Positions p b n) ≤ S.card + 2*count p b n r q + 2 := by
  let I := phaseSet p b n r (Anchor b q δ)
  let S := phaseSet p b n r (Helper b q δ)
  have hI (i) (hi : i ∈ I) : Anchor b q δ (angle p b n r i) := (mem_filter.mp hi).2
  have hS (j) (hj : j ∈ S) : Helper b q δ (angle p b n r j) := (mem_filter.mp hj).2
  refine ⟨I,S,disjoint_left.mpr (fun i hi hj => (hS i hj).1 (hI i hi).1),
    fun i hi => (hI i hi).2, fun j hj => (hS j hj).2, ?_, ?_, ?_⟩
  · exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(hI i hi).1⟩)
  · apply charge_both
    intro x hx
    exact or_iff_not_imp_left.mpr (anchor_step hq hp hd hm hx)
  · have hd' : 1 ≤ δ*b := hm.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
    have less := charge_both p b n r (fun y => ¬Helper b q δ y) (Noise b q) (by
      intro x hx
      contrapose! hx
      exact helper_step hq hd' hx.1 hx.2)
    have eq : Sᶜ = phaseSet p b n r (fun y => ¬Helper b q δ y) := by
      ext i; simp [S, phaseSet]
    rw [← eq, card_compl] at less
    unfold count
    omega

/-- A bound depending only on the support count of the two words at a fixed
common reference. The constant on the right can be made arbitrarily small. -/
theorem sparse_decay (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair)
    (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a) (hp : 0 < δ) (hd : δ ≤ 1/2)
    (hlarge : 1 ≤ δ^2*b) (m : ℕ) (hm : 1 ≤ δ * (m+1:ℕ))
    (hsmall : (exteriorSize p b:ℝ) + ((m+1)*count p b n r q:ℕ) + 4 ≤ δ * b)
    {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1) (ht' : 4*Real.sqrt δ + 16*δ ≤ τ^2) :
    τ^2 * ‖fourierSum p b n t r‖ ≤
      τ^count p b n r q * Fintype.card (Orders p b n t) := by
  obtain ⟨I,S,dis,mark,aux,hk,hk',hs⟩ := sparse_selection p b n r hq hp hd hlarge
  have less : I.card * m ≤ S.card := by
    have h := hsmall.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
    have h' : 2*(exteriorSize p b + (m+1)*count p b n r q + 4) ≤ b := by
      exact_mod_cast (show 2*((exteriorSize p b:ℝ) + ((m+1)*count p b n r q:ℕ) + 4) ≤ b by linarith)
    rw [Nat.add_mul, Nat.one_mul] at h'
    rw [(size_facts p hb he hn hr t).2] at hs
    rw [Nat.mul_comm I.card]
    have := Nat.mul_le_mul_left m hk
    omega
  have cost : (exteriorSize p b:ℝ) + ((m+1)*I.card:ℕ) + 4 ≤ δ * b := by
    apply le_trans _ hsmall
    gcongr
  have key := marks hb he hn hr hz r hp hd I S m hm mark aux dis less cost
  apply (mul_le_mul_of_nonneg_left key (sq_nonneg τ)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ τ^2 * (τ^2)^I.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' _) (sq_nonneg _)
    _ = τ^(2*I.card+2) := by rw [pow_add, pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_of_le_one ht hu hk'

end Niceness.Audit.Joint.Perm
