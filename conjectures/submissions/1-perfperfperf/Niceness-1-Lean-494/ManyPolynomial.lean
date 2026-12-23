import ManyPartition

/-! # A common grid for arbitrary lists of shifted square and cube digits -/
noncomputable section
namespace Niceness.Audit.Many
open Polynomial Finset

variable {b N : ℕ} [NeZero b]

def powerInput (x h : ℤ) (j b i : ℕ) : Polynomial ℝ :=
  (C (x:ℝ) + C (h:ℝ)*X)^j * C (((b^i:ℕ):ℝ)⁻¹)

theorem input_degree (x h : ℤ) {j : ℕ} (hj : j ≤ 3) (b i : ℕ) :
    (powerInput x h j b i).natDegree ≤ 3 := by
  have hq : (C (x:ℝ) + C (h:ℝ)*X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  exact (natDegree_mul_C_le _ _).trans ((natDegree_pow_le_of_le j hq).trans (by simpa using hj))

theorem input_eval (x h z : ℤ) (j b i : ℕ) :
    (powerInput x h j b i).eval (z:ℝ) = (((x+h*z)^j:ℤ):ℝ) / ((b^i:ℕ):ℝ) := by
  simp [powerInput,div_eq_mul_inv]

theorem input_read (x h z : ℤ) (j i : ℕ) :
    readDigit b (powerInput x h j b i) z =
      (ZMod.finEquiv b).symm (((x+h*z)^j / (b^i:ℕ) : ℤ) : ZMod b) := by
  rw [readDigit,input_eval,Int.floor_div_natCast,Int.floor_intCast]

theorem input_grid (x h : ℤ) (j : ℕ) {i : ℕ} (hi : i ≤ N) :
    ∃ u : ℤ → Fin (b^N), ∀ z : ℤ, Int.fract ((powerInput x h j b i).eval (z:ℝ)) = grid (u z) := by
  apply grid_exists
  intro z
  refine ⟨(x+h*z)^j * (b^(N-i) : ℕ),?_⟩
  have hb := NeZero.pos b
  rw [input_eval,show (b^N:ℕ) = b^i*b^(N-i) by rw [←pow_add,Nat.add_sub_of_le hi]]
  rw [Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity),Int.cast_mul,Int.cast_natCast]

theorem input_grids {I : Type} (x h : I → ℤ) (j i : I → ℕ) (hi : ∀ t, i t ≤ N) :
    ∃ u : I → ℤ → Fin (b^N), ∀ t (z : ℤ), Int.fract ((powerInput (x t) (h t) (j t) b (i t)).eval
      (z:ℝ)) = grid (u t z) :=
  Classical.axiomOfChoice (fun t => input_grid (x t) (h t) (j t) (hi t))

theorem cut_data {I Y : Type} [Fintype I] {M a : ℕ} [NeZero M] [NeZero a]
    {P : I → Polynomial ℝ} (hp : ∀ i, (P i).natDegree ≤ 3)
    {x : I → ℤ → Fin M} (hx : ∀ i (z : ℤ), Int.fract ((P i).eval (z:ℝ)) = grid (x i z))
    (j : Choices I a) {δ : ℝ} (ha : 2/(a:ℝ) ≤ δ)
    (ι : Y → I) (hι : ∀ y, ι y ∉ exceptions j) :
    Scalar 1 (fun z => (piece x j z:ℂ)) ∧
    Row.Mask (fun (_ : Unit) z => (piece x j z:ℂ)) (Function.support (piece x j)) ∧
    FloorRow.Window (fun y => P (ι y)) (Function.support (piece x j)) δ := by
  refine ⟨piece_scalar hp hx j,⟨?_,?_⟩,piece_window ha hx j ι hι⟩
  · intro _ z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (piece_pos _ _ _)]
    exact piece_cap _ _ _
  · intro _ z hz
    exact Complex.ofReal_eq_zero.mpr (show piece x j z = 0 from not_not.mp hz)

end Niceness.Audit.Many

#print axioms Niceness.Audit.Many.cut_data
#print axioms Niceness.Audit.Many.input_grids
#print axioms Niceness.Audit.Many.discard
