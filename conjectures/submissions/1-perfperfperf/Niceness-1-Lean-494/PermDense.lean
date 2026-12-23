import PermCode

/-!
# Dense parameters yield many disjoint separated pairs

If no pair remains, pick two unused consecutive places in the square word.
One is close to a point with denominator b-1. By the choice of the pair,
every unused place in either word is close to that same point.
-/
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset
open scoped Classical

variable {p : Params} {b n : ℕ} {t : Target b} {r : FreqPair}

theorem consecutive (E : Finset (Positions p b n)) (r : FreqPair)
    (h : 2 * (E.card+1) ≤ width p b n 2) :
    ∃ i ∉ E, ∃ j ∉ E, angle p b n r j = angle p b n r i * b := by
  let f : Fin (E.card+1) → Positions p b n :=
    fun i => Sum.inl ⟨2*i.val,by omega⟩
  let g : Fin (E.card+1) → Positions p b n :=
    fun i => Sum.inl ⟨2*i.val+1,by omega⟩
  by_contra! hbad
  have some_slot (i : Fin (E.card+1)) : ∃ j : ↥E, j.val = f i ∨ j.val = g i := by
    by_cases fi : f i ∈ E
    · exact ⟨⟨_,fi⟩,Or.inl rfl⟩
    have gi : g i ∈ E := by
      by_contra gn
      apply hbad _ fi _ gn
      simp only [angle, phaseAt, f, g, Sum.elim_inl, pow_succ, mul_assoc]
    exact ⟨⟨_,gi⟩,Or.inr rfl⟩
  choose a ha using some_slot
  have inj : Function.Injective a := by
    intro i j hij
    have xi := ha i
    rw [hij] at xi
    rcases xi with xi|xi <;> rcases ha j with xj|xj <;>
      have hx := xi.symm.trans xj <;> simp only [f, g, Sum.inl.injEq, Fin.mk.injEq] at hx <;>
      exact Fin.ext (by omega)
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin, Fintype.card_coe] at size
  omega

theorem reference (hb : 2 ≤ b) (z : ℤ) :
    ∃ a : ℕ, a < b-1 ∧ ∃ w : ℤ,
      (a:ℝ)/(↑(b-1:ℕ):ℝ) + w = (z:ℝ)/((b:ℝ)-1) := by
  let d : ℤ := (b-1:ℕ)
  have hp : 0 < d := by unfold d; omega
  have hlo := Int.emod_nonneg z hp.ne'
  have hhi := Int.emod_lt_of_pos z hp
  let a := (z%d).toNat
  have ha : (a:ℤ) = z%d := Int.toNat_of_nonneg hlo
  have hda : a < b-1 := by unfold d at *; omega
  have h : (a:ℝ) + ((b:ℝ)-1)*(↑(z/d):ℝ) = z := by
    have hi : (a:ℤ)+d*(z/d) = z := by rw [ha]; exact Int.emod_add_mul_ediv _ _
    have eq : (a:ℝ)+(↑d : ℝ)*(↑(z/d):ℝ) = z := by exact_mod_cast hi
    rw [show (↑d:ℝ) = (b:ℝ)-1 by unfold d; push_cast [show 1 ≤ b by omega]; ring] at eq
    exact eq
  refine ⟨a,hda,z/d,?_⟩
  rw [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
  have bp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have pos : 0 < (b:ℝ)-1 := by linarith
  field_simp
  linarith

theorem cluster (hb : 2 ≤ b) {x y : ℝ} {z w : ℤ} {q : ℝ}
    (hc : |x*b-x-z| * b < 1/10) (hq : q+w = (z:ℝ)/((b:ℝ)-1))
    (hy : ∃ a : ℤ, |y-x-a| * b < 1/10) : ¬Noise b q y := by
  have bp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have pos : 0 < (b:ℝ)-1 := by linarith
  have eq := (eq_div_iff pos.ne').mp hq
  have e : x*b-x-z = (x-(q+w))*((b:ℝ)-1) := by rw [← eq]; ring
  rw [e, abs_mul, abs_of_pos pos] at hc
  have h : |x-(q+w)| * b < 1/10 := by
    calc
      _ ≤ |x-(q+w)| * ((b:ℝ)-1) * b :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (abs_nonneg _) (by linarith)) (Nat.cast_nonneg _)
      _ < _ := hc
  obtain ⟨a,ha⟩ := hy
  have key := round_le (y-q) (w+a)
  rw [show y-q-((w+a:ℤ):ℝ) = (y-x-a) + (x-(q+w)) by push_cast; ring] at key
  have h' := mul_le_mul_of_nonneg_right (key.trans (abs_add_le _ _)) (Nat.cast_nonneg (α := ℝ) b)
  unfold Noise offset
  rw [add_mul] at h'
  linarith

def Far (p : Params) (b n : ℕ) (r : FreqPair) (i j : Positions p b n) :=
  ∀ z : ℤ, 1/10 ≤ |angle p b n r i - angle p b n r j - z| * b

theorem next_pair (hb : 2 ≤ b) (r : FreqPair) (E : Finset (Positions p b n))
    (hroom : 2 * (E.card+1) ≤ width p b n 2)
    (hdense : ∀ a : ℕ, a < b-1 → E.card < count p b n r ((a:ℝ)/(↑(b-1:ℕ):ℝ))) :
    ∃ i ∉ E, ∃ j ∉ E, Far p b n r i j := by
  unfold Far
  by_contra! hclose
  obtain ⟨i,hi,j,hj,hj'⟩ := consecutive E r hroom
  obtain ⟨z,hz⟩ := hclose _ hj _ hi
  rw [hj'] at hz
  obtain ⟨a,ha,w,hw⟩ := reference hb z
  apply (not_le.mpr (hdense a ha))
  apply card_le_card
  intro y hy
  by_contra hn
  exact cluster hb hz hw (hclose y hn _ hi) (mem_filter.mp hy).2


/-- Decay in the dense case, uniformly against any weight that depends only
on a prescribed set of reserved positions. -/
theorem dense_weighted (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair)
    (B : Finset (Positions p b n)) (K : ℕ)
    (hroom : 2 * (B.card+2*K+1) ≤ width p b n 2)
    (hsmall : 1000 * (exteriorSize p b + (B.card + 2*K) + 4) ≤ b)
    (hdense : ∀ a : ℕ, a < b-1 → B.card+2*K < count p b n r ((a:ℝ)/(↑(b-1:ℕ):ℝ)))
    {Z : Orders p b n t → ℂ} (hZ : Depends B Z) :
    ‖∑ e : Orders p b n t, term (tone p b n t r) e * Z e‖ ≤
      (9999/10000:ℝ)^K * ∑ e, ‖Z e‖ := by
  have hf := tone_norm p b n t r
  induction K generalizing B Z with
  | zero =>
    rw [pow_zero, one_mul]
    simpa only [norm_mul, term_unit hf, one_mul] using
      norm_sum_le univ (fun e => term (tone p b n t r) e * Z e)
  | succ K ih =>
    obtain ⟨i,hi,j,hj,hij⟩ := next_pair hb r B (by omega) (fun a ha => by
      have := hdense a ha; omega)
    let G : Finset (Positions p b n) := {i,j}
    let E := B ∪ G
    have cardE : E.card ≤ B.card+2 :=
      (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_insert_le i {j}).trans_eq (by rw [card_singleton])) _)
    have hs : 1000 * (exteriorSize p b + E.card + 4) ≤ b := by omega
    have free : Eᶜ.Nonempty := by
      rw [← card_pos, card_compl, (size_facts p hb he hn hr t).2]
      omega
    have h : Good (tone p b n t r) E G i (9999/10000) := good_pair hb he hn hr hz hs hij
    have dis : Disjoint G B := by simp only [G, disjoint_insert_left, disjoint_singleton_left,hi,hj,
      not_false_eq_true, and_self]
    let Z' := fun e => Z e * factorAt (tone p b n t r) G i e
    have dep : Depends E Z' := by
      intro e e' eq
      unfold Z'
      rw [hZ e e' (fun x hx => eq x (mem_union_left _ hx)),
        factor_deps _ h.1 e e' (fun x hx => eq x (mem_union_right _ hx))]
    have ind := ih E (by omega) (by omega) (fun a ha => by have := hdense a ha; omega) dep
    have hz' : Depends B (fun e => ‖Z e‖) := fun e e' eq => congrArg norm (hZ e e' eq)
    have red := factor_saving hf (residual_card hb he hn hr hz).symm free hz'
      (fun e => norm_nonneg _) subset_union_left subset_union_right dis h
    rw [insert_factor hf h.1 dis hZ, pow_succ, mul_assoc]
    simp only [mul_assoc]
    refine ind.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Z', norm_mul] using red

theorem dense_decay (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b) (hr : Room p b n)
    (hz : 0 < assignments p b n t) (r : FreqPair) (K : ℕ)
    (hroom : 2 * (2*K+1) ≤ width p b n 2)
    (hsmall : 1000 * (exteriorSize p b + 2*K + 4) ≤ b)
    (hdense : ∀ a : ℕ, a < b-1 → 2*K < count p b n r ((a:ℝ)/(↑(b-1:ℕ):ℝ))) :
    ‖fourierSum p b n t r‖ ≤ (9999/10000:ℝ)^K * Fintype.card (Orders p b n t) := by
  have ans := dense_weighted hb he hn hr hz r ∅ K (by simpa) (by simpa) (by simpa)
    (Z := fun _ => 1) (fun _ _ _ => rfl)
  simpa only [fourierSum, term, mul_one, norm_one, sum_const, card_univ, nsmul_eq_mul] using ans

end Niceness.Audit.Joint.Perm
