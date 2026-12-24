import Joined
import Consequences
import SievePos

/-!
# Conjecture 2 is false, and nice numbers exist

`conjecture_one` reaches `conj1` through `of_strips`, `of_two_windows`, `of_many` and
`of_original_products`. That last step builds, unconditionally, the finite bounds
`Joint.Bounds p b t` for every large base `b` in the family, and only then
specialises them to `conj1` via `Joint.fixed_accuracy`. Here the same unconditional
bounds are instead fed into `Joint.finite_bounds` and `Joint.observed_ordinary`,
giving `11·M ≤ 25·#(nice numbers of base b)`, and into the package's own
`not_conj2_of_growth` and `unbounded_roots_of_growth` argument.
-/
noncomputable section
namespace Niceness.Audit.Corollaries
open Real Joint SparseWork

/-- The unconditional estimate `ActualMany`, exactly as `conjecture_one` builds it. -/
theorem actual_many : Circle.ActualMany :=
  Many.actual_many_localized (a := PairedLayout.radius)
    (by unfold PairedLayout.radius; norm_num) (by unfold PairedLayout.radius; norm_num)
    UpperLayout.upper_estimate PairedLayout.paired StripLayout.strips

/-- The body of `of_original_products` and `all_but_coefficient`, stopped just
before `fixed_accuracy`. -/
theorem eventual_bounds :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∀ t : Target b, ∃ p, Bounds p b t := by
  have hc : 1 ≤ rate := by norm_num [rate]
  obtain ⟨η₀,hη,h20,hM⟩ := mixing_exponential rate hc
  let p : Params := ⟨rate,η₀⟩
  have h0 : 0 < p.η := hη
  have h1 : p.η ≤ 1/20 := h20
  have hs := SparseWork.sparse_comparison (p := p) rfl h0 h1
  obtain ⟨B,hB⟩ := fixed_of_discrepancy
    (Circle.discrepancy_of_original hc h0.le h1 (density_pos h0) hs Core.actual_far actual_many)
  obtain ⟨M,hm⟩ := hM p rfl h0.le le_rfl (1/5) (by norm_num)
  obtain ⟨E,he⟩ := Low.eventual_exterior h0 h1
  refine ⟨B+M+E, fun b hf hb t => ⟨p,h0.le,h1,hB b hf (by omega) t,?_,he b hf (by omega) t⟩⟩
  intro n hn hz
  linarith [hm b hf (by omega) n hn t hz]

/-- For every large base in the family, the nice numbers number at least `11/25`
of the random-digit main term. -/
theorem many_nice :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → 11 * mainTerm b ≤ 25 * ((niceList b).length : ℝ) := by
  obtain ⟨B,hB⟩ := eventual_bounds
  refine ⟨max B 2, fun b hf hb => ?_⟩
  have h2 : 2 ≤ b := (le_max_right _ _).trans hb
  have he : Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact even_two.pow_of_ne_zero (by omega)
  obtain ⟨p,hp⟩ := hB b hf ((le_max_left _ _).trans hb) none
  have := (finite_bounds hf h2 he hp).1
  rwa [observed_ordinary h2] at this

/-- Growth of the count. The exponent is 2/3 rather than the 3/4 of the
package's conditional `growth_of_uniform`, because the unconditional bound gives
only `#nice ≥ (22/25)·b^{3L/4}`. -/
theorem growth (B : ℕ) :
    ∃ b ≥ B, (b : ℝ)^((2/3 : ℝ)*rootLen b) ≤ (niceList b).length := by
  obtain ⟨D,hD⟩ := many_nice
  obtain ⟨R,hR⟩ := exists_nat_gt (Real.exp 40)
  obtain ⟨b,hf,hb,ha⟩ := big_square_base (max (max B D) (max 200 R))
  have b2 : 200 ≤ b := by omega
  have hr : (R : ℝ) ≤ b := by exact_mod_cast (show R ≤ b by omega)
  have hl : 40 ≤ log (b : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hR.le.trans hr)
  have lo := hD b hf (by omega)
  have hm := mainTerm_lower b2 hl ha
  have bp : (0:ℝ) < b := by positivity
  have br : (200:ℝ) ≤ b := by exact_mod_cast b2
  have hL : (12:ℝ) ≤ rootLen b := by
    exact_mod_cast (show 12 ≤ rootLen b by unfold rootLen; omega)
  have hsplit : (b:ℝ)^((3/4 : ℝ)*rootLen b) =
      (b:ℝ)^((2/3 : ℝ)*rootLen b) * (b:ℝ)^((rootLen b : ℝ)/12) := by
    rw [← Real.rpow_add bp]; ring_nf
  have hbig : (b:ℝ) ≤ (b:ℝ)^((rootLen b : ℝ)/12) := by
    conv_lhs => rw [← Real.rpow_one (b:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpos : 0 ≤ (b:ℝ)^((2/3 : ℝ)*rootLen b) := by positivity
  refine ⟨b, by omega, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hbig hpos]

/-- `not_conj2_of_growth` (RAMBound.lean) with the exponent 2/3. -/
theorem not_conj2 : ¬ conj2 := by
  rintro ⟨ε, hε, p, g, hg, hrun⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (hg.def (show (0 : ℝ) < 1 / 12 by norm_num))
  obtain ⟨b, hb, hlarge⟩ := growth (max B 2)
  have hb2 : 2 ≤ b := (le_max_right B 2).trans hb
  have hg' := hB b ((le_max_left B 2).trans hb)
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hg'
  have hgub : g b ≤ 1 / 12 * (rootLen b : ℝ) := (le_abs_self _).trans hg'
  have hL : 0 < rootLen b := by unfold rootLen; omega
  have hL' : 0 < (rootLen b : ℝ) := by exact_mod_cast hL
  have hexp : (1 / 2 - ε) * rootLen b + g b < (2 / 3 : ℝ) * rootLen b := by
    linarith [mul_pos hε hL']
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨t, c, hr, hout, htime⟩ := hrun b hb2
  have hcost : ((niceList b).length : ℝ) ≤ c := by
    exact_mod_cast niceList_length_le_cost hb2 hr hout
  exact (Real.rpow_lt_rpow_of_exponent_lt hb1 hexp).not_ge
    (hlarge.trans (hcost.trans htime))

/-- `unbounded_roots_of_growth` (Consequences.lean) with the exponent 2/3. -/
theorem nice_numbers_unbounded (B : ℕ) : ∃ b ≥ B, ∃ n ≥ B, Nice b n := by
  obtain ⟨b,hb,hm⟩ := growth (B+20)
  have hlen : (1:ℝ) ≤ 2/3 * rootLen b := by
    have hn : (2:ℝ) ≤ rootLen b := by exact_mod_cast (show 2 ≤ rootLen b by unfold rootLen; omega)
    linarith
  have hR : (b : ℝ) ≤ (niceList b).length := calc
    _ = (b : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) hlen).trans hm
  have hc : b ≤ ((I b).filter (Nice b)).card := by
    rw [niceList, Finset.length_sort] at hR
    exact_mod_cast hR
  refine ⟨b, by omega, ?_⟩
  by_contra! hn
  have hsub : (I b).filter (Nice b) ⊆ Finset.range B := by
    intro n hmem
    exact Finset.mem_range.mpr (lt_of_not_ge (fun hl => hn n hl (Finset.mem_filter.mp hmem).2))
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

/-- A second nice number: one in a base other than 10. -/
theorem exists_other_nice : ∃ b n, Nice b n ∧ b ≠ 10 := by
  obtain ⟨b,hb,n,-,hn⟩ := nice_numbers_unbounded 11
  exact ⟨b,n,hn,by omega⟩

/-- Every large enough base of the family has a nice number. `many_nice` gives
`11·M ≤ 25·#nice`, and `SievePos.A_pos` gives `M > 0` from `|A_b| > 0`. -/
theorem every_large_base :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∃ n, Nice b n := by
  obtain ⟨D,hD⟩ := many_nice
  refine ⟨max D (2^7), fun b hf hb => ?_⟩
  have h7 : 2^7 ≤ b := (le_max_right _ _).trans hb
  have hA := SievePos.A_pos hf h7
  have h2 : 2 ≤ b := by omega
  have hM : 0 < mainTerm b := by
    unfold mainTerm
    have hb1 : (0:ℝ) < (b:ℝ) - 1 := by
      have : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
      linarith
    have ha : (0:ℝ) < (A b).card := by exact_mod_cast hA
    have hfac : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
    have hp : (0:ℝ) < (b:ℝ)^b := by positivity
    exact mul_pos ha (div_pos (mul_pos hb1 hfac) hp)
  have hl := hD b hf ((le_max_left _ _).trans hb)
  have hpos : 0 < (niceList b).length := by
    have : (0:ℝ) < (niceList b).length := by linarith
    exact_mod_cast this
  obtain ⟨n, hn⟩ := List.exists_mem_of_length_pos hpos
  exact ⟨n, (mem_niceList h2).mp hn⟩

end Niceness.Audit.Corollaries

#print axioms Niceness.Audit.Corollaries.not_conj2
#print axioms Niceness.Audit.Corollaries.nice_numbers_unbounded
#print axioms Niceness.Audit.Corollaries.exists_other_nice
#print axioms Niceness.Audit.Corollaries.every_large_base

/-! ### The statements, spelled out with the repository's definitions -/

example : ¬ Niceness.conj2 := Niceness.Audit.Corollaries.not_conj2

/-- For every bound `B` there is a base `b ≥ B` and a root `n ≥ B` whose square and
cube, written in base `b`, use every digit `0, …, b-1` exactly once. -/
example : ∀ B : ℕ, ∃ b ≥ B, ∃ n ≥ B,
    (Nat.digits b (n ^ 2) ++ Nat.digits b (n ^ 3)).Perm (List.range b) :=
  Niceness.Audit.Corollaries.nice_numbers_unbounded

#print Niceness.Nice
#print Niceness.word
#print Niceness.Pandigital

/-- Every large enough base `2^k` with `k ≥ 3` and `4 ∤ k` has a root `n` whose
square and cube, in that base, use every digit exactly once. -/
example : ∃ B : ℕ, ∀ k : ℕ, 3 ≤ k → ¬ 4 ∣ k → B ≤ 2 ^ k → ∃ n : ℕ,
    (Nat.digits (2 ^ k) (n ^ 2) ++ Nat.digits (2 ^ k) (n ^ 3)).Perm (List.range (2 ^ k)) := by
  obtain ⟨B, hB⟩ := Niceness.Audit.Corollaries.every_large_base
  exact ⟨B, fun k h3 h4 hb => hB (2 ^ k) ⟨k, h3, h4, rfl⟩ hb⟩
