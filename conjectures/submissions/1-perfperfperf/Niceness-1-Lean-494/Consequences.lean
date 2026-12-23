import Levels
import RAMBound
import Sieve
import Estimate

/-!
# What the main term would imply
The distribution statement below is a hypothesis of the final theorem.
No theorem in this file proves it. The axiom list of the conditional theorem
must be read together with the type.
-/
namespace Niceness.Audit
open Real Finset

/-- The restriction of the manuscript's distribution claim to the two
kinds of profiles needed in the problem, summed over compatible classes. -/
def UniformCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    |((niceList b).length : ℝ) - mainTerm b| ≤ ε * mainTerm b ∧
    ∀ p ∈ swaps b, |4 * (profileCount b p.1 p.2 : ℝ) - mainTerm b| ≤ ε * mainTerm b

theorem aggregate_error (h : UniformCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
      |(Q b 2 3 0 : ℝ) - mainTerm b| ≤ ε * mainTerm b ∧
      |4 * (Q b 2 3 1 : ℝ) - ((swaps b).card : ℝ) * mainTerm b| ≤
        (swaps b).card * (ε * mainTerm b) := by
  obtain ⟨B,hB⟩ := h ε hε
  refine ⟨B, ?_⟩
  intro b hf hb
  have ⟨a,d⟩ := hB b hf hb
  have hbe : 2 ≤ b ∧ Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact ⟨by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega),
      even_two.pow_of_ne_zero (by omega)⟩
  rw [q_zero_eq_niceList hbe.1 hbe.2, q_one_eq_sum, Nat.cast_sum]
  refine ⟨a, ?_⟩
  let u := fun p : ℕ × ℕ => 4 * (profileCount b p.1 p.2 : ℝ) - mainTerm b
  have hh : |∑ p ∈ swaps b, u p| ≤ ∑ _p ∈ swaps b, ε * mainTerm b :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum d)
  simpa only [u, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm ε] using hh

theorem growth_of_uniform (h : UniformCount) (B : ℕ) :
    ∃ b ≥ B, (b : ℝ)^((3/4 : ℝ)*rootLen b) ≤ (niceList b).length := by
  obtain ⟨D,hD⟩ := h (1/2) (by norm_num)
  obtain ⟨R,hR⟩ := exists_nat_gt (Real.exp 40)
  obtain ⟨b,hf,hb,ha⟩ := big_square_base (max (max B D) (max 200 R))
  have b2 : 200 ≤ b := by omega
  have hr : (R : ℝ) ≤ b := by exact_mod_cast (show R ≤ b by omega)
  have hl : 40 ≤ log (b : ℝ) := by
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (hR.le.trans hr)
  have lo := (abs_le.mp (hD b hf (by omega)).1).1
  exact ⟨b, by omega, (mainTerm_lower b2 hl ha).trans (by linarith)⟩

theorem unbounded_roots_of_growth
    (h : ∀ B : ℕ, ∃ b ≥ B, (b : ℝ)^((3/4 : ℝ)*rootLen b) ≤ (niceList b).length)
    (B : ℕ) : ∃ b ≥ B, ∃ n ≥ B, Nice b n := by
  obtain ⟨b,hb,hm⟩ := h (B+20)
  have hlen : (1:ℝ) ≤ 3/4 * rootLen b := by
    have hn : (2:ℝ) ≤ rootLen b := by exact_mod_cast (show 2 ≤ rootLen b by unfold rootLen; omega)
    linarith
  have hR : (b : ℝ) ≤ (niceList b).length := calc
    _ = (b : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) hlen).trans hm
  have hc : b ≤ ((I b).filter (Nice b)).card := by
    rw [niceList, length_sort] at hR
    exact_mod_cast hR
  refine ⟨b, by omega, ?_⟩
  by_contra! hn
  have hsub : (I b).filter (Nice b) ⊆ range B := by
    intro n hmem
    exact mem_range.mpr (lt_of_not_ge (fun hl => hn n hl (mem_filter.mp hmem).2))
  have := card_le_card hsub
  rw [card_range] at this
  omega

/-- Conditional deduction using the two upstream statements. -/
theorem consequences (h : UniformCount) :
    conj1 ∧ ¬conj2 ∧ (∀ B : ℕ, ∃ b ≥ B, ∃ n ≥ B, Nice b n) :=
  ⟨conj1_of_uniform_relative_error mainTerm h, not_conj2_of_growth (growth_of_uniform h),
   unbounded_roots_of_growth (growth_of_uniform h)⟩

end Niceness.Audit
