import AllRows
import FloorRow

/-! Applying the iterative bound to the actual floors of a vector of polynomials.
All tests in a single row can be multiplied into a single 1-bounded function.
It sees its own variable shifted by the floor vector, and all later variables. -/
noncomputable section
namespace Niceness.Audit.FloorRow
open Row
open scoped BigOperators
variable {X U : Type} [DecidableEq X] [Fintype X] [Fintype U] [Nonempty U]
  {b r R M : ℕ} [NeZero b] {h : U → ℤ} {S : Set ℤ} {δ : ℝ}

def Grouped (b : ℕ) (P : X → Polynomial ℝ) (F : Unit → ℤ → ℂ) :
    (r : ℕ) → (Aux (X → ZMod b) r → ℤ → ℂ) → Prop
  | 0, G => G = F
  | r+1, G => ∃ (Y : Aux (X → ZMod b) r → ℤ → ℂ)
      (f : Aux (X → ZMod b) r → (X → ZMod b) → ℂ),
      (∀ a y, ‖f a y‖ ≤ 1) ∧ Grouped b P F r Y ∧
      ∀ (a : Aux (X → ZMod b) r) (y : X → ZMod b) z,
        G (a,y) z = f a (y + digits b P z) * Y a z

variable {P : X → Polynomial ℝ} {F : Unit → ℤ → ℂ} {G : Aux (X → ZMod b) r → ℤ → ℂ}

omit [DecidableEq X] [NeZero b] in
theorem stack_of_grouped (hp : ∀ i, (P i).natDegree ≤ 3) (hw : Window P S δ)
    (hd : 0 ≤ δ) (hf : Mask F S) (hg : Grouped b P F r G) :
    Stack ι (π b) δ S 0 F r G := by
  induction r with
  | zero =>
    rw [Grouped] at hg
    rw [Stack]
    exact ⟨hg, hf⟩
  | succ r ih =>
    rw [Grouped] at hg
    obtain ⟨Y,f,hf',hY,he⟩ := hg
    let t : Term (X → ℝ) (X → ℤ) (X → ZMod b) (Aux (X → ZMod b) r) :=
      ⟨triple P, floors P, f, hf'⟩
    rw [Stack]
    refine ⟨[t], Y, by simp [family], ?_, ih hY, ?_⟩
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact fits_floors P hp hd hw
    intro a y z
    rw [he]
    simp only [val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl

theorem remove_grouped_floors (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : Mask F S) (hg : Grouped b P F r G) :
    ‖𝔼 a, 𝔼 z : Fin R, G a z.val‖ ≤ envelope R M h (Depth.totalDirections r) F :=
  remove_all_rows ι (π b) lattice hR hh (stack_of_grouped hp hw (by positivity) hf hg)

end Niceness.Audit.FloorRow
