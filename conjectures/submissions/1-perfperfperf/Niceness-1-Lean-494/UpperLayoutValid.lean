import UpperLayoutBlocks

/-!
# Every other block meets the nuisance range and disjointness conditions
-/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical
variable {b L g t j u : ℕ} [NeZero b]

theorem left (L g t j u : ℕ) (h : u<j) :
    top L g t u ≤ start L g t j := by
  have e := Nat.mul_le_mul_right t (show u+1 ≤ j from h)
  rw [Nat.succ_mul] at e
  unfold top start digits lenAI
  omega

theorem disjoint (L g t j u : ℕ) (h : u≠j) :
    (b^top L g t u ∣ b^top L g t j ∧ b^top L g t u * b^digits L g t j ∣ b^top L g t j) ∨
    (b^top L g t j ∣ b^top L g t u ∧ b^top L g t j * b^digits L g t u ≤ b^top L g t u) := by
  rcases h.lt_or_gt with h|h
  · left
    have a := left L g t j u h
    constructor
    · apply pow_dvd_pow
      exact a.trans (Nat.le_add_right _ _)
    rw [← pow_add]
    exact pow_dvd_pow _ (Nat.add_le_add_right a _)
  right
  have a := left L g t u j h
  constructor
  · exact pow_dvd_pow _ (a.trans (Nat.le_add_right _ _))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (NeZero.pos b) (Nat.add_le_add_right a _)

theorem valid_square (l : Scale L g t) (f : WeightsAI b)
    (hu : u ∈ piecesAI (squareDigits g) t) (Q K : ℕ) :
    (pieces f 2 (bottom L g) (squareDigits g) t u).Valid
      (b^g) (period b L g) Q K (b^t) := by
  have bp := NeZero.pos b
  have up := (pieceAI l.tp).mp hu
  refine ⟨pow_pos bp _,pow_pos bp _,Nat.pow_le_pow_right bp (min_le_left _ _),.inl ⟨rfl,?_⟩⟩
  change b^bottom L g ≤ b^(bottom L g + u*t) ∧ b^(bottom L g + u*t) ≤ b^bottom L g*(b^g)^220
  rw [← pow_mul,← pow_add]
  exact ⟨Nat.pow_le_pow_right bp (Nat.le_add_right _ _),
    Nat.pow_le_pow_right bp (by unfold squareDigits at up;omega)⟩

theorem valid_cube (l : Scale L g t) (f : WeightsAI b)
    (hu : u ∈ piecesAI (cubeDigits L g) t) (hne : u≠j) :
    (pieces f 3 (cubeStart L g) (cubeDigits L g) t u).Valid
      (b^g) (period b L g) (b^top L g t j) (b^digits L g t j) (b^t) := by
  have bp := NeZero.pos b
  have up := (pieceAI l.tp).mp hu
  have ro := l.room
  have e : (pieces f 3 (cubeStart L g) (cubeDigits L g) t u).top = b^top L g t u :=
    (pow_add _ _ _).symm
  refine ⟨pow_pos bp _,pow_pos bp _,Nat.pow_le_pow_right bp (min_le_left _ _),
    .inr ⟨rfl,?_,?_,?_,?_⟩⟩
  · change b^bottom L g ≤ b^(cubeStart L g + u*t) ∧
      b^(cubeStart L g + u*t) ≤ (b^bottom L g)^2*(b^g)^240
    rw [← pow_mul,← pow_mul,← pow_add]
    unfold bottom cubeStart
    unfold cubeDigits at up
    exact ⟨Nat.pow_le_pow_right bp (by omega),Nat.pow_le_pow_right bp (by omega)⟩
  · change b^bottom L g*(b^g)^23 ≤ b^(cubeStart L g + u*t)
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right bp
    unfold bottom cubeStart;omega
  · rw [e,period,← pow_mul]
    exact (le_total _ _).imp (pow_dvd_pow b) (pow_dvd_pow b)
  rw [e]
  exact disjoint L g t j u hne

theorem valid (l : Scale L g t) (f h : WeightsAI b) {u : ℕ ⊕ ℕ} (hu : u ∈ others L g t j) :
    (list f h L g t u).Valid (b^g) (period b L g) (b^top L g t j) (b^digits L g t j) (b^t) := by
  obtain ⟨hn,ha⟩ := mem_erase.mp hu
  unfold indices at ha
  cases u with
  | inl i => exact valid_square l f (inl_mem_disjSum.mp ha) _ _
  | inr i => exact valid_cube l h (inr_mem_disjSum.mp ha) (fun e => hn (congrArg Sum.inr e))

end Niceness.Audit.UpperLayout
