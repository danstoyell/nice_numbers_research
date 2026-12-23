import ManyRoots

/-! # Discarding diagonal choices of the scalar partition on both words -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Real
open scoped Classical

variable {I : Type} [Fintype I] {b a n M H : ℕ} {η B : ℝ} {J t : I → ℕ}

def inputs (b : ℕ) (J t : I → ℕ) (i : I) := powerInput 0 1 (J i) b (t i)

theorem edge_single (hH : 0 < H) (ha : 16*H ≤ a)
    (ht : ∀ i, t i < J i * rootLen b)
    (hinj : Function.Injective (fun i => (J i,t i)))
    (S : Finset I) (hs : S ⊆ edge a (inputs b J t) (n:ℤ))
    (j : ℕ) (hj : ∀ i ∈ S, J i = j) :
    S.card ≤ (nearSet b (j*rootLen b) j H n).card := by
  apply card_le_card_of_injOn t
  · intro i hi
    have hi' := (mem_filter.mp (hs hi)).2
    have h₁ := ht i
    simp only [inputs,input_eval,hj i hi,zero_add,one_mul,Int.cast_pow,
      Nat.cast_pow] at hi'
    simp only [Int.cast_natCast] at hi'
    rw [hj i hi] at h₁
    apply mem_filter.mpr
    refine ⟨mem_range.mpr h₁,edge_of_fract ?_ hH⟩
    have hh : 1/(a:ℝ) ≤ 1/(16*H) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ha)
    rcases hi' with h|h
    · exact Or.inl (h.trans_le hh)
    · right
      linarith
  · intro i hi k hk he
    exact hinj (Prod.ext ((hj i hi).trans (hj k hk).symm) he)

theorem edge_count (hH : 0 < H) (ha : 16*H ≤ a)
    (ht : ∀ i, t i < J i * rootLen b)
    (hinj : Function.Injective (fun i => (J i,t i))) (hj : ∀ i, J i = 2 ∨ J i = 3)
    (n : ℕ) :
    (edge a (inputs b J t) (n:ℤ)).card ≤ (nearSet b (2*rootLen b) 2 H n).card +
      (nearSet b (3*rootLen b) 3 H n).card := by
  rw [←card_filter_add_card_filter_not (s := edge a (inputs b J t) (n:ℤ))
    (p := fun i => J i = 2)]
  exact Nat.add_le_add (edge_single hH ha ht hinj _ (filter_subset _ _) 2
    (fun _ hi => (mem_filter.mp hi).2)) (edge_single hH ha ht hinj _ (filter_subset _ _) 3
    (fun i hi => (hj i).resolve_left (mem_filter.mp hi).2))

theorem edge_subset (hb : 2 ≤ b) (hH : 0 < H) (ha : 16*H ≤ a)
    (ht : ∀ i, t i < J i * rootLen b)
    (hinj : Function.Injective (fun i => (J i,t i))) (hj : ∀ i, J i = 2 ∨ J i = 3) (η : ℝ) :
    (A b).filter (fun n : ℕ => ⌈η*b⌉₊ ≤ (edge a (inputs b J t) (n:ℤ)).card) ⊆ crowded b H η := by
  intro n hn
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  apply mem_filter.mpr
  constructor
  · rw [mem_range,← (Joint.root_size hb hn).2]
    exact lt_pow_len hb _
  · apply (Nat.le_ceil _).trans
    exact_mod_cast h.trans (edge_count hH ha ht hinj hj n)

theorem discard_sieve [NeZero M] [NeZero a]
    (hb : 2 ≤ b) (hH : 0 < H) (ha : 16*H ≤ a)
    (ht : ∀ i, t i < J i * rootLen b)
    (hinj : Function.Injective (fun i => (J i,t i))) (hj : ∀ i, J i = 2 ∨ J i = 3)
    {x : I → ℤ → Fin M}
    (hx : ∀ i (z : ℤ), Int.fract ((inputs b J t i).eval (z:ℝ)) = grid (x i z))
    (η : ℝ) :
    (∑ n ∈ A b, ∑ j ∈ (univ : Finset (Choices I a)).filter
      (fun j => ⌈η*b⌉₊ ≤ (exceptions j).card), piece x j (n:ℤ)) ≤
      ((crowded b H η).card:ℝ) := by
  apply le_trans (sum_le_sum (fun (n : ℕ) _ => discard a ⌈η*b⌉₊ hx (n:ℤ)))
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (edge_subset hb hH ha ht hinj hj η))

end Niceness.Audit.Many
