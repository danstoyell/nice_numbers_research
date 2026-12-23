import ManyEndpoint
import ManyScalar
import ManyLinear

/-!
# Structured factors, scalar cutoffs and linear windows in one estimate
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset Row FloorRow AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {U X : Type} [Fintype U] [Nonempty U] [Fintype X] {R M r b : ℕ} [NeZero b]
    {h : U → ℤ} {P : X → Polynomial ℝ} {S : Set ℤ}
    {f : ℤ → ℂ} {A : ℤ → ℂ} {C B : ℝ} {w : X → Fin b → ℂ}

theorem endpoint_nonneg (k : ℕ) : 0 ≤ endpoint k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [endpoint]; positivity

theorem structured_scalar (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hM : 4*(M:ℝ)/R ≤ 1) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : unitAE f) (ha : Scalar B A) (ha' : Mask (fun _ => A : Unit → ℤ → ℂ) S)
    (hB : 1 ≤ B) (hc : 0 ≤ C) (hw' : ∀ i, Cost r C (w i)) :
    let k := 4 + Depth.totalDirections r
    ‖𝔼 z : Fin R, (∏ i, w i (readDigit b (P i) z.val)) * (A z.val * f z.val)‖ ^ (2^k) ≤
      (C ^ Fintype.card X * B)^(2^k) *
        (shifted R h k (fun _ => f) + endpoint k * (4*M/R)) := by
  intro k
  have hF : Mask (fun _ => f : Unit → ℤ → ℂ) Set.univ :=
    ⟨fun _ => hf,fun _ _ hz => (hz (Set.mem_univ _)).elim⟩
  have hAF : Mask (attach A (fun _ => f)) S := by
    constructor
    · intro a z
      rw [attach,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha'.1 a z)).trans (hf z)
    intro a z hz
    simp [attach,show A z = 0 from ha'.2 a z hz]
  have hbound := (eliminate_fin hp hw hR hh hAF hc hw').trans
    (mul_le_mul_of_nonneg_left (scalar_bound hR hh _ hB ha hF) (by positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) hbound (2^k)).trans
  rw [←mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_left (envelope_power hR hM h k hF)
    (by have := zero_le_one.trans hB; positivity)

theorem mixed {p : LawAE} (hs : Samples p h) (hp : ∀ i, (P i).natDegree ≤ 3)
    (hw : Window P S (1/2^(Depth.totalDirections r+3)))
    (hR : 0 < R) (hM : 4*(M:ℝ)/R ≤ 1) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hf : unitAE f) (ha : Scalar B A) (ha' : Mask (fun _ => A : Unit → ℤ → ℂ) S)
    (hB : 1 ≤ B) (hc : 0 ≤ C) (hw' : ∀ i, Cost r C (w i))
    (l : List (StageAE R)) (hl : l ≠ [])
    (he : endpoint (4 + Depth.totalDirections r) * (4*M/R) ≤ 1) :
    let k := 4 + Depth.totalDirections r
    let n := k + l.length
    ‖𝔼 z : Fin R, (∏ i, w i (readDigit b (P i) z.val)) *
        (A z.val * fullAE f l z.val)‖ ^ (2^n) ≤
      (C ^ Fintype.card X * B)^(2^n) *
        (cubeAE R (List.replicate k p ++ l.map StageAE.law) f +
          2^k * budgetAE l + 4^(2^l.length) * (endpoint k * (4*M/R))) := by
  intro k n
  have bound := structured_scalar hp hw hR hM hh (full_capAE l hf) ha ha' hB hc hw'
  obtain ⟨h₀,h₁⟩ := shifted_bounds h k hR (full_capAE l hf)
  have hE : 0 ≤ endpoint k * (4*M/R) :=
    mul_nonneg (endpoint_nonneg k) (by positivity)
  have hB₀ := zero_le_one.trans hB
  rw [show 2^n = 2^k * 2^l.length from pow_add _ _ _,pow_mul,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) bound _).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (power_error h₀ (h₁.trans (by norm_num)) hE he _).trans
    (add_le_add_left (shifted_linear hs k hR l hl hf) _)

end Niceness.Audit.Many
