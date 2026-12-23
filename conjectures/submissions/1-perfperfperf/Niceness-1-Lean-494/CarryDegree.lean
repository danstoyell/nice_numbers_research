import CarryRigid

/-!
# Lowering the order of a near-maximal cube on a cyclic alphabet

The unit step supplies the initial bound. The rigidity estimate prevents
the error from accumulating as the unit step generates the whole group.
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℂ} {ε δ : ℝ}

theorem flat_raise (n : ℕ) (hf : UnitMask f) (h : Flat 1 ε f) :
    Flat (n+1) (2^n * ε) f := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact flat_up _ hf ih

theorem flat_step (n : ℕ) (hf : UnitMask f) (h : Flat (n+3) ε f)
    (hε : 2*ε ≤ 1/4) (u v : G)
    (hu : Flat (n+1) (1/4) (diff u f)) (hv : Flat (n+1) (1/4) (diff v f)) :
    Flat (n+1) (1/4) (diff (u+v) f) := by
  apply flat_mono _ hε
  apply rigid n (diff_unit hf _) _ (h (u+v))
  rw [diff_add hf]
  simpa only [show (1:ℝ)/4+1/4=1/2 by norm_num] using
    flat_mul _ (diff_unit hf u) hu (flat_shift _ u hv)

theorem flat_generator (n : ℕ) (hf : UnitMask f) (h : Flat (n+3) ε f)
    (hε : 2*ε ≤ 1/4) (v : G) (hv : Flat (n+1) (1/4) (diff v f)) (k : ℕ) :
    Flat (n+1) (1/4) (diff (k • v) f) := by
  induction k with
  | zero =>
    have he : diff (0:G) f = (1 : G → ℂ) := by
      funext x
      simp [diff, cancel (hf x)]
    rw [zero_smul, he]
    have hu : UnitMask (1 : G → ℂ) := fun _ => by simp
    have h1 : Flat 1 0 (1 : G → ℂ) := by intro x; simp [Flat, cost, diff]
    apply flat_mono _ _ (flat_raise n hu h1)
    simp
  | succ k ih =>
    rw [succ_nsmul]
    exact flat_step n hf h hε _ _ ih hv

variable {b : ℕ} [NeZero b] {g : Fin b → ℂ}

open Fin.NatCast in
theorem cyclic_drop (n : ℕ) (hg : UnitMask g) (h : Flat (n+3) ε g)
    (hε : 2*ε ≤ 1/4) (hgen : Flat (n+1) (1/4) (diff 1 g)) :
    Flat (n+2) (2*ε) g := by
  intro x
  apply rigid _ (diff_unit hg x) _ (h x)
  have he : x.val • (1 : Fin b) = x := by
    rw [nsmul_one]
    exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  apply flat_mono _ (by norm_num : (1:ℝ)/4 ≤ 1/2)
  simpa only [he] using flat_generator n hg h hε 1 hgen x.val

theorem to_two (n : ℕ) (hg : UnitMask g) (h : Flat (n+2) ε g)
    (hε : 2^n * ε ≤ 1/4) (hgen : Flat 1 ε (diff 1 g)) :
    Flat 2 (2^n * ε) g := by
  induction n generalizing ε with
  | zero => simpa using h
  | succ n ih =>
    have hn : 0 ≤ ε := by
      have hu : 𝔼 x, ‖1 - diff 1 (diff 1 g) x‖ ≤ ε := hgen _
      exact (expect_nonneg fun _ _ => norm_nonneg _).trans hu
    have he : 2*ε ≤ 1/4 := by
      apply le_trans _ hε
      apply mul_le_mul_of_nonneg_right _ hn
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega)
    have h1 : Flat (n+1) (1/4) (diff 1 g) := by
      apply flat_mono _ _ (flat_raise n (diff_unit hg 1) hgen)
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ n)) hn).trans hε
    rw [pow_succ, mul_assoc] at hε ⊢
    exact ih (cyclic_drop n hg h he h1) hε (flat_mono _ (by linarith) hgen)

end Niceness.Audit.Carry
