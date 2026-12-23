import ManyDiscard
import ManyConclusion

/-! # An admissible scalar factor on a canonical square-length band -/
noncomputable section
namespace Niceness.Audit.Many
open Niceness.Audit.Circle Finset FloorRow
open scoped Classical

variable {b s r a M : ℕ} {T : Finset (Fin b)} {W : ℤ → ℂ}

/-- Exponent and place of an original position. -/
def exponent (s : ℕ) (i : Fin b) : ℕ := if i.val < s then 2 else 3

def place (s : ℕ) (i : Fin b) : ℕ := if i.val < s then i.val else i.val-s

theorem exponent_cases (s : ℕ) (i : Fin b) : exponent s i = 2 ∨ exponent s i = 3 := by
  unfold exponent
  split <;> simp

theorem address_inj (s : ℕ) :
    Function.Injective (fun i : Fin b => (exponent s i,place s i)) := by
  intro i k h
  simp only [Prod.mk.injEq,exponent,place] at h
  exact Fin.ext (by split_ifs at h <;> omega)

theorem place_lt (hf : b ∈ powTwoFamily) (hs : (band b s).Nonempty) (i : Fin b) :
    place s i < exponent s i * rootLen b := by
  obtain ⟨n,hn⟩ := hs
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  have h := Joint.legal_bands hf hn
  dsimp only at h
  unfold place exponent
  split <;> omega

def argument (b s : ℕ) (x h : ℤ) (i : Fin b) := powerInput x h (exponent s i) b (place s i)

theorem arg_degree (s : ℕ) (x h : ℤ) (i : Fin b) :
    (argument b s x h i).natDegree ≤ 3 :=
  input_degree x h (by have := exponent_cases s i; omega) b _

theorem arg_eval (s : ℕ) (x h z : ℤ) (i : Fin b) :
    (argument b s x h i).eval (z:ℝ) = (argument b s 0 1 i).eval ((x+h*z:ℤ):ℝ) := by
  unfold argument
  rw [input_eval,input_eval,one_mul,zero_add]

theorem arg_grids [NeZero b] (hf : b ∈ powTwoFamily) (hs : (band b s).Nonempty) :
    ∃ u : Fin b → ℤ → Fin (b^(3*rootLen b)),
      ∀ i (z : ℤ), Int.fract ((argument b s 0 1 i).eval (z:ℝ)) = grid (u i z) := by
  apply input_grids (fun _ => 0) (fun _ => 1) (exponent s) (place s)
  intro i
  have h := place_lt hf hs i
  rcases exponent_cases s i with h'|h' <;> rw [h'] at h <;> omega

/-- Local support and the scalar expansion needed for elimination in every progression. -/
def Localized (r s : ℕ) (T : Finset (Fin b)) (W : ℤ → ℂ) : Prop :=
  (∀ z, ‖W z‖ ≤ 1) ∧ (∀ x h : ℤ, Scalar 1 (fun z => W (x+h*z))) ∧
    ∀ i ∉ T, ∃ c : ℝ, ∀ z ∈ Function.support W,
      Int.fract ((argument b s 0 1 i).eval (z:ℝ)) ∈ Set.Icc c (c+1/2^(Depth.totalDirections r+3))

theorem Localized.window (hw : Localized r s T W) {X : Type} (i : X → Fin b)
    (hi : ∀ j, i j ∉ T) (x h : X → ℤ) {S : Set ℤ}
    (hs : ∀ j z, z ∈ S → W (x j+h j*z) ≠ 0) :
    Window (fun j => argument b s (x j) (h j) (i j)) S (1/2^(Depth.totalDirections r+3)) := by
  intro j
  obtain ⟨c,hc⟩ := hw.2.2 (i j) (hi j)
  refine ⟨c,?_⟩
  intro z hz
  rw [arg_eval]
  exact hc _ (hs j z hz)

theorem piece_localized [NeZero M] [NeZero a]
    {u : Fin b → ℤ → Fin M}
    (hu : ∀ i (z : ℤ), Int.fract ((argument b s 0 1 i).eval (z:ℝ)) = grid (u i z))
    (ha : 2/(a:ℝ) ≤ 1/2^(Depth.totalDirections r+3)) (j : Choices (Fin b) a)
    (he : exceptions j ⊆ T) : Localized r s T (fun z => (piece u j z:ℂ)) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (piece_pos _ _ _)]
    exact piece_cap _ _ _
  · intro x h
    apply piece_scalar (arg_degree s x h) (x := fun i z => u i (x+h*z)) _ j
    intro i z
    rw [arg_eval,hu]
  · intro i hi
    obtain ⟨c,hc⟩ := piece_window ha hu j (fun _ : Unit => i)
      (fun _ h => hi (he h)) ()
    refine ⟨c,?_⟩
    intro z hz
    exact hc z (fun h => hz (Complex.ofReal_eq_zero.mpr h))

end Niceness.Audit.Many
