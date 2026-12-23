import UpperTarget

/-! # Comparison of true and linearized digits outside the boundary set -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {K Q : ℕ} {R V N ε : ℝ} {x y h z : ℤ}

def original (K Q : ℕ) (x h z : ℤ) := phase K Q (x+h+z)

def boundary (K Q : ℕ) (ε : ℝ) (x h z : ℤ) : ℝ :=
  if edgeAD ε (original K Q x h z) then 2 else 0

theorem taylor_index (hr : 0 ≤ R) (hv : R ≤ V) (hn : V ≤ N)
    (hx : |(x:ℝ)| ≤ N) (hh : |(h:ℝ)| ≤ V) (hz : |(z:ℝ)| ≤ R)
    (he : (K:ℝ)*(16*N*V*R/Q) ≤ ε) :
    |line K Q x h z - original K Q x h z| ≤ ε := by
  unfold line original phase
  push_cast
  rw [← mul_sub,← sub_div, abs_mul, Nat.abs_cast, abs_div, Nat.abs_cast, abs_sub_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (taylor hr hv hn hx hh hz) (by positivity)) (by positivity)) he

theorem compare_digit (hr : 0 ≤ R) (hv : R ≤ V) (hn : V ≤ N)
    (hx : |(x:ℝ)| ≤ N) (hh : |(h:ℝ)| ≤ V) (hz : |(z:ℝ)| ≤ R)
    (he : (K:ℝ)*(16*N*V*R/Q) ≤ ε) {f : ZMod K → ℂ} (hf : boundedAE f) :
    ‖f (index K (original K Q x h z)) - f (index K (line K Q x h z))‖ ≤
      boundary K Q ε x h z := by
  unfold boundary
  split
  · apply (norm_sub_le _ _).trans
    exact (add_le_add (hf _) (hf _)).trans (by norm_num)
  · rename_i hb
    rw [index_stable (taylor_index hr hv hn hx hh hz he) hb,sub_self,norm_zero]

def actualPair (Q : ℕ) (f : ZMod K → ℂ) (x h z : ℤ) :=
  f (index K (original K Q x 0 z)) * conj (f (index K (original K Q x h z)))

theorem product_diff {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*conj b-c*conj d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a*conj d) _).trans
  rw [← mul_sub, ← sub_mul, ← map_sub,norm_mul,norm_mul,
    RCLike.norm_conj,RCLike.norm_conj,add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem compare_pair (hr : 0 ≤ R) (hv : R ≤ V) (hn : V ≤ N)
    (hx : |(x:ℝ)| ≤ N) (hh : |(h:ℝ)| ≤ V) (hz : |(z:ℝ)| ≤ R)
    (he : (K:ℝ)*(16*N*V*R/Q) ≤ ε) {f : ZMod K → ℂ} (hf : boundedAE f) :
    ‖actualPair Q f x h z - pair Q f x h z‖ ≤
      boundary K Q ε x 0 z + boundary K Q ε x h z := by
  unfold actualPair pair
  refine (product_diff (hf _) (hf _)).trans (add_le_add ?_ (compare_digit hr hv hn hx hh hz he hf))
  exact compare_digit hr hv hn hx (by simpa using hr.trans hv : |((0:ℤ):ℝ)| ≤ V) hz he hf

theorem compare_four [NeZero Q] (hr : 0 ≤ R) (hv : R ≤ V) (hn : V ≤ N)
    (hx : |(x:ℝ)| ≤ N) (hy : |(y:ℝ)| ≤ N) (hh : |(h:ℝ)| ≤ V) (hz : |(z:ℝ)| ≤ R)
    (he : (K:ℝ)*(16*N*V*R/Q) ≤ ε) {f : ZMod K → ℂ} (hf : boundedAE f) :
    ‖actualPair Q f x h z * conj (actualPair Q f y h z) - targetAH Q (slope x) (slope y) f
      (phase K Q x) (phase K Q (x+h)) (phase K Q y) (phase K Q (y+h)) z‖ ≤
      (boundary K Q ε x 0 z + boundary K Q ε x h z) +
      (boundary K Q ε y 0 z + boundary K Q ε y h z) := by
  rw [target_four]
  apply (product_diff _ _).trans (add_le_add (compare_pair hr hv hn hx hh hz he hf)
    (compare_pair hr hv hn hy hh hz he hf))
  all_goals
    simp only [actualPair,pair,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

end Niceness.Audit.Upper
