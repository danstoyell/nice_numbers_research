import ManyCut
import ManyCorrelation

/-! # Applying the finite partition to the fractional parts of a polynomial -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Joint
open scoped BigOperators ComplexConjugate

variable {M a : ℕ} [NeZero M] [NeZero a]

theorem grid_exists (p : Polynomial ℝ)
    (h : ∀ z : ℤ, ∃ n : ℤ, p.eval (z:ℝ) * M = n) :
    ∃ x : ℤ → Fin M, ∀ z : ℤ, Int.fract (p.eval (z:ℝ)) = grid (x z) := by
  suffices ∀ z : ℤ, ∃ x : Fin M, Int.fract (p.eval (z:ℝ)) = grid x from Classical.axiomOfChoice this
  intro z
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  obtain ⟨n,hn⟩ := h z
  let t := p.eval (z:ℝ)
  let r := n - ⌊t⌋ * M
  have hr : (r:ℝ) = Int.fract t * M := by
    rw [Int.fract,sub_mul]
    unfold r
    push_cast
    rw [←hn]
  have h0 : 0 ≤ r := by
    exact_mod_cast (show (0:ℝ) ≤ r by rw [hr]; exact mul_nonneg (Int.fract_nonneg _) (by positivity))
  have h1 : r < M := by
    exact_mod_cast (show (r:ℝ) < M by
      rw [hr]; exact mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one _))
  refine ⟨⟨r.toNat,by omega⟩,?_⟩
  change Int.fract t = (r.toNat:ℝ)/M
  rw [show (r.toNat:ℝ) = (r:ℝ) by exact_mod_cast Int.toNat_of_nonneg h0,
    hr,mul_div_cancel_right₀ _ hM.ne']

theorem gate_scalar {p : Polynomial ℝ} (hp : p.natDegree ≤ 3)
    {x : ℤ → Fin M} (hx : ∀ z : ℤ, Int.fract (p.eval (z:ℝ)) = grid (x z))
    (i : Fin a × Fin a) :
    Scalar 1 (fun z => (gate i (x z):ℂ)) := by
  let f := fun (j : Fin a) (t : Fin M) => if bin a t = j then (1:ℂ) else 0
  have hf (j : Fin a) (t : Fin M) : ‖f j t‖ ≤ 1 := by unfold f; split <;> simp
  let c := fun k => Carry.fourier (f i.1) k * conj (Carry.fourier (f i.2) k)
  let q := fun k : Fin M => Polynomial.C (-(k.val:ℝ)) * p
  apply Scalar.from_polynomials c q (corr_mass _ _ (hf _) (hf _))
  · intro k
    exact (Polynomial.natDegree_C_mul_le _ _).trans hp
  intro z
  have he : (gate i (x z):ℂ) = 𝔼 y : Fin M, f i.1 (y+x z) * conj (f i.2 y) := by
    rw [gate,Complex.ofReal_expect]
    apply expect_congr rfl
    intro y _
    by_cases h₁ : bin a (y+x z) = i.1 <;> by_cases h₂ : bin a y = i.2 <;>
      simp [f,h₁,h₂,Prod.ext_iff]
  rw [he,corr_value]
  apply sum_congr rfl
  intro k _
  apply congrArg (c k * ·)
  rw [Carry.tone_formula,Joint.Perm.wave_star]
  apply Joint.Perm.wave_mod ((k.val : ℤ)*⌊p.eval (z:ℝ)⌋)
  simp only [q,Polynomial.eval_mul,Polynomial.eval_C,Int.cast_mul,Int.cast_natCast]
  rw [div_mul_eq_mul_div, mul_div_assoc, ←show grid (x z) = (x z).val / (M:ℝ) from rfl]
  rw [←hx,Int.fract]
  ring

end Niceness.Audit.Many
