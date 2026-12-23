import Joint
import Completion
/-!
# Combining the pointwise permutation estimate with the exterior estimate

The pointwise error is proportional to the number of matching injections.
Controlling it by an absolute constant instead would lose exponential precision.
All three analytic inputs are propositions with explicit quantifiers.
-/

noncomputable section
namespace Niceness.Audit.Joint
open Finset Real Filter
open scoped Topology

def inventory (b : ℕ) (t : Target b) (i : Fin b) : ℕ :=
  match t with
  | none => 1
  | some u => qty u.val.1 u.val.2 i.val

theorem multiplicity (b : ℕ) (t : Target b) :
    (Completion.D (inventory b t) : ℝ) = factor t := by
  cases t with
  | none => simp [factor, Completion.D, inventory]
  | some u =>
    obtain ⟨⟨i,j⟩,hm⟩ := u
    have ha : i < b/2 ∧ j < b/2 ∧ i ≠ j := mem_swaps.mp hm
    let x : Fin b := ⟨2*i, by omega⟩
    let y : Fin b := ⟨2*j+1, by omega⟩
    have hd : Completion.D (inventory b (some ⟨(i,j),hm⟩)) = 4 := by
      apply Completion.D_level_one (i := x) (j := y)
      · intro h
        have he : 2*i = 2*j+1 := congrArg Fin.val h
        omega
      · simp [inventory, qty, x]
      · simp [inventory, qty, y, show (2*j+1)/2 = j by omega]
      · intro k hk hl
        have hk' : k.val ≠ 2*i := fun he => hk (Fin.ext he)
        have hl' : k.val ≠ 2*j+1 := fun he => hl (Fin.ext he)
        simp only [inventory, qty]
        split_ifs <;> omega
    rw [hd]
    norm_num [factor]

def shell (p : Params) (b n j : ℕ) : List ℕ :=
  let w := Nat.digits b (n^j)
  w.take (guard p b) ++ w.drop (guard p b + width p b n j)

def exteriorCount (p : Params) (b n : ℕ) (i : Fin b) : ℕ :=
  (shell p b n 2 ++ shell p b n 3).count i.val

def assignments (p : Params) (b n : ℕ) (t : Target b) : ℝ :=
  (Completion.Z (inventory b t) (exteriorCount p b n) : ℝ)

theorem assignments_bounds (p : Params) (b n : ℕ) (t : Target b) :
    0 ≤ assignments p b n t ∧ assignments p b n t ≤ factor t := by
  unfold assignments
  rw [← multiplicity]
  exact ⟨by positivity, Nat.cast_le.mpr (Completion.Z_le_D _ _)⟩

def exteriorSize (p : Params) (b : ℕ) : ℕ := 4 * guard p b

def mainPerInjection (b r : ℕ) : ℝ :=
  ((b : ℝ)-1) * (↑(b-r).factorial : ℝ) / (b:ℝ)^(b-r)

def expectedInjections (b r : ℕ) : ℝ :=
  (A b).card * ((b.descFactorial r : ℝ) / (b:ℝ)^r)

theorem product_formula {b r : ℕ} (h : r ≤ b) :
    mainPerInjection b r * expectedInjections b r = mainTerm b := by
  have hf : ((b-r).factorial : ℝ) * (b.descFactorial r : ℝ) = (b.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  have hp : (b:ℝ)^(b-r) * (b:ℝ)^r = (b:ℝ)^b := by rw [← pow_add, Nat.sub_add_cancel h]
  unfold mainPerInjection expectedInjections mainTerm
  rw [← hf, ← hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def model (p : Params) (b n : ℕ) (t : Target b) : ℝ :=
  mainPerInjection b (exteriorSize p b) * assignments p b n t

/-- Section 12, only the required compatible cases. -/
def PermutationEstimate (p : Params) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    ∀ t : Target b, ∀ n ∈ A b,
      |localValue p b n t - model p b n t| ≤ δ * model p b n t

/-- Section 13, with the number of assignments, rather than distinctness. -/
def ExteriorEstimate (p : Params) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    exteriorSize p b ≤ b ∧ ∀ t : Target b,
    |(∑ n ∈ A b, assignments p b n t) - expectedInjections b (exteriorSize p b)| ≤
      δ * expectedInjections b (exteriorSize p b)

theorem main_of_parts (p : Params) (hp : PermutationEstimate p) (he : ExteriorEstimate p) :
    MainEvaluation p := by
  intro ε hε
  let δ := min 1 (ε/3)
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hd2 : δ ≤ ε/3 := min_le_right _ _
  obtain ⟨P,hP⟩ := hp δ hd
  obtain ⟨E,hE⟩ := he δ hd
  refine ⟨P + E + 2, ?_⟩
  intro b hf hb t
  obtain ⟨hr,ht⟩ := hE b hf (by omega)
  have hbr : 2 ≤ (b:ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
  have hc : 0 ≤ mainPerInjection b (exteriorSize p b) := by
    unfold mainPerInjection
    have : 0 ≤ (b:ℝ)-1 := by linarith
    positivity
  let S := ∑ n ∈ A b, model p b n t
  have hs : |value p b t - S| ≤ δ * S := by
    unfold S value
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hP b hf (by omega) t))
  have hs' : |S - mainTerm b| ≤ δ * mainTerm b := by
    unfold S model
    rw [← mul_sum, ← product_formula hr, ← mul_sub, abs_mul, abs_of_nonneg hc, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (ht t) hc
  have hmain : 0 ≤ mainTerm b := by
    rw [← product_formula hr]
    unfold expectedInjections
    positivity
  have hs2 : S ≤ 2 * mainTerm b := by
    linarith [(abs_le.mp hs').2, mul_le_mul_of_nonneg_right hd1 hmain]
  apply (abs_sub_le (value p b t) S (mainTerm b)).trans
  linarith [mul_le_mul_of_nonneg_left hs2 hd.le, mul_le_mul_of_nonneg_right hd2 hmain]

theorem combined (p : Params) (hd : Discrepancy p)
    (hp : PermutationEstimate p) (he : ExteriorEstimate p) :
    Niceness.conj1 ∧ Tendsto observedRatio (atTop ⊓ 𝓟 powTwoFamily) (𝓝 4) :=
  reduction p hd (main_of_parts p hp he)

end Niceness.Audit.Joint
