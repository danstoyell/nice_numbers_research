import NicenessConjectures.Lemmas

/- The branching cap varies with the level. A lexicographic decrease alone
   would give pointwise termination but would not supply the uniform bound. -/
namespace Niceness.Audit.Depth
open Finset

def Drops (a b c x y z : ℕ) : Prop :=
  x < a ∨ x = a ∧ (y < b ∨ y = b ∧ z < c)

/-- Upper bound n on the current list size doubles at each difference. -/
inductive Chain : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
| stop (a b c n) : Chain a b c n 0
| more {a b c n x y z k} (drop : Drops a b c x y z)
    (hx : x ≤ 2*n) (hy : y ≤ 2*n) (hz : z ≤ 2*n)
    (tail : Chain x y z (2*n) k) : Chain a b c n (k+1)

private theorem max3 (n : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (h : ∀ x y z, ∃ K, ∀ k, P x y z k → k ≤ K) :
    ∃ K, ∀ x y z, x ≤ n → y ≤ n → z ≤ n → ∀ k, P x y z k → k ≤ K := by
  choose f hf using h
  let box := range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))
  refine ⟨box.sup (fun p => f p.1 p.2.1 p.2.2), ?_⟩
  intro x y z hx hy hz k hk
  apply (hf x y z k hk).trans
  exact le_sup (f := fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2)
    (show (x,y,z) ∈ box by simp [box, hx, hy, hz])

theorem depth_bound (a b c n : ℕ) : ∃ K, ∀ k, Chain a b c n k → k ≤ K := by
  induction a using Nat.strong_induction_on generalizing b c n with
  | ind a ha =>
    induction b using Nat.strong_induction_on generalizing c n with
    | ind b hb =>
      induction c using Nat.strong_induction_on generalizing n with
      | ind c hc =>
        have sub (x y z : ℕ) :
            ∃ K, ∀ k, Drops a b c x y z ∧ Chain x y z (2*n) k → k ≤ K := by
          by_cases hd : Drops a b c x y z
          · have ad : ∃ K, ∀ k, Chain x y z (2*n) k → k ≤ K := by
              rcases hd with dx | ⟨rfl,dy | ⟨rfl,dz⟩⟩
              · exact ha x dx y z (2*n)
              · exact hb y dy z (2*n)
              · exact hc z dz (2*n)
            exact ⟨ad.choose, fun k hk => ad.choose_spec k hk.2⟩
          · exact ⟨0, fun _ hk => (hd hk.1).elim⟩
        obtain ⟨K,hK⟩ := max3 (2*n)
          (fun x y z k => Drops a b c x y z ∧ Chain x y z (2*n) k) sub
        refine ⟨K+1, ?_⟩
        intro k hk
        cases hk with
        | stop => omega
        | more hd hx hy hz tail => exact Nat.succ_le_succ (hK _ _ _ hx hy hz _ ⟨hd,tail⟩)

theorem uniform (n : ℕ) : ∃ K, ∀ a b c, a ≤ n → b ≤ n → c ≤ n →
    ∀ k, Chain a b c n k → k ≤ K :=
  max3 n (fun a b c k => Chain a b c n k) (fun a b c => depth_bound a b c n)

noncomputable def perRow (n : ℕ) := 1 + (uniform (2*n)).choose

/-- A single initial clearing, then any sequence of admissible pivots. -/
theorem perRow_spec (n a b c k : ℕ) (ha : a ≤ 2*n) (hb : b ≤ 2*n) (hc : c ≤ 2*n)
    (hk : Chain a b c (2*n) k) : 1 + k ≤ perRow n :=
  Nat.add_le_add_left ((uniform (2*n)).choose_spec a b c ha hb hc k hk) _

noncomputable def totalDirections : ℕ → ℕ
  | 0 => 0
  | r+1 => totalDirections r + perRow (2 ^ totalDirections r)

end Niceness.Audit.Depth
