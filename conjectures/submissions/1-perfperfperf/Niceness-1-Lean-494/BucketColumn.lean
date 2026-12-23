import BucketMoment
import UpperSlopePool

/-! From a bound on four translates to a bound pooled over d. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real Upper UpperSlope
open scoped Classical ComplexConjugate

variable {R P W T m d : ℕ} {G : ℕ → ℂ} {y : ℝ}

theorem small_column (h : Cell R P W (m*d)) (rl : 1000 ≤ R)
    (hd : d ≤ R^25) (p : ℕ)
    (ha : ∀ i ∈ range W, ∃ a : ℤ, |6*(m:ℝ)*((p+i:ℕ):ℝ)/P-a| ≤ 2/(R:ℝ)^100)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hy : 1/(R:ℝ) ≤ y^4)
    (he : moment R P T W (m*d) p G ≤ W*(T:ℝ)^2*R*y^4) :
    column R P T W (m*d) p G ≤ W*(T:ℝ)*(3*y^2) := by
  have rp := h.rp
  have e := to_moment h rl hd p ha hg T
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<R by positivity)
  have u := (div_le_iff₀ (by positivity : (0:ℝ)<R)).mp hy
  have v : 2*W*(T:ℝ)^2 ≤ 2*W*(T:ℝ)^2*R*y^4 := by
    convert mul_le_mul_of_nonneg_left u (show 0 ≤ 2*W*(T:ℝ)^2 by positivity) using 1 <;> ring
  apply e.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add he v) (show (0:ℝ) ≤ 2*W by positivity)).trans
  linarith [show 0 ≤ (W:ℝ)^2*T^2*R*y^4 by positivity]

def Plenty (R W P T : ℕ) (m : ℕ → ℕ) (G : ℕ → ℂ) (y : ℝ) : Prop :=
  ∀ d ∈ range (R^25), R^20 ≤ d → ¬ R ∣ d → ∀ a ∈ range (R^210), ¬ R ∣ m a →
    moment R P T W (m a*d) (W*a) G ≤ W*(T:ℝ)^2*R*y^4

theorem pooled {u : ℕ → ℕ} (sel : Selection R W P u) (rl : 1000 ≤ R)
    (room : R^20000 ≤ W) (base : P=W*R^210) (tp : 0 < T)
    (hg : ∀ x, ‖G x‖ ≤ 1) (hy : 1/(R:ℝ) ≤ y^4)
    (good : Plenty R W P T u G y) :
    (∑ d ∈ (range (R^25)).erase 0, ∑ a ∈ range (R^210),
      column R P T W (u a*d) (W*a) G)
        ≤ ((R^25:ℕ):ℝ)*P*(3*y^2 + 1028/R)*T := by
  have rp : 0 < R := by omega
  have wp : 0 < W := (pow_pos rp 20000).trans_le room
  have bound := sel.pool rl wp base (show 0 ≤ 3*y^2 by positivity)
    (fun d a => column R P T W (u a*d) (W*a) G/(T:ℝ))
  apply (div_le_iff₀ (show 0 < (T:ℝ) by positivity)).mp
  simp_rw [sum_div]
  apply bound
  · intro d hd a _
    have hp := Nat.pos_of_ne_zero (mem_erase.mp hd).1
    have hu := (mem_range.mp (mem_of_mem_erase hd)).le
    exact (div_le_iff₀ (by positivity)).mpr (column_cap (sel.cell rl room base a hp hu) hg _)
  · intro d hd hl hn a ha hx
    have dp := (pow_pos rp 20).trans_le hl
    have du := (mem_range.mp hd).le
    have z := small_column (sel.cell rl room base a dp du) rl du (W*a)
      (fun i hi => sel.approx_all rl wp base a (mem_range.mp hi)) hg hy (good d hd hl hn a ha hx)
    exact (div_le_iff₀ (by positivity)).mpr (z.trans_eq (by ring))

end Niceness.Audit.Bucket
