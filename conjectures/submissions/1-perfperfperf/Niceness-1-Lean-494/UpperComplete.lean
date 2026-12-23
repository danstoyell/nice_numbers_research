import BucketReduction
import UpperLayoutPlenty
import UpperLayoutGrowth
import UpperLayoutRate
import UpperNormalize

/-! Upper cubic digits, with arbitrary other positions, at any prescribed exponential precision. -/
noncomputable section
namespace Niceness.Audit.UpperLayout
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical
set_option maxRecDepth 5000

theorem upper_estimate : Many.Top (Many.upper radius) := by
  refine ⟨order,?_⟩
  intro lam B hl hB
  obtain ⟨D,hd,hd'⟩ := rate hB
  obtain ⟨M,hM⟩ := growth hd
  have cp : (0:ℝ) < count := by unfold count; positivity
  refine ⟨lam/count,D,by positivity,hd,M+5000000000,?_⟩
  intro b hf hb inst s F hu C den hC hp
  let g := rootLen b/100000
  let t := g/1000
  have l : Scale (rootLen b) g t := at_scale (by unfold rootLen; omega)
  have bp : 0 < b := by omega
  have rb : b ≤ b^g := Nat.le_self_pow l.gp.ne' _
  have h := hM b (by omega) l
  have hr : exp (D*b) ≤ ((b^g:ℕ):ℝ) :=
    h.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right bp (by have := l.grid;omega)))
  have e := hd' b bp
  have dy : UpperSlope.Dyadic b := by obtain ⟨j,_,_,hj⟩ := hf; exact ⟨j,hj⟩
  let y := exp (-(B+10)*b)
  have yp : 0 ≤ y := (exp_pos _).le
  have yu : y ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (Nat.cast_nonneg _))
  rw [Many.Bound,Circle.bandSum,Circle.band,sum_filter]
  refine le_trans ?_ (normalize hf (by omega) B)
  apply Weyl.sieve_bound (by omega)
  intro ξ
  rw [Core.actual (by omega) hu,l.canonical (by omega), expansion]
  have ht (i j) : ‖Core.band_test s i j‖ ≤ 1 := by
    simp only [Core.band_test]; split <;> simp
  let f := Core.weights 0 F hu
  let k := Core.weights s F hu
  have w := Bucket.reduction (by omega : 1000 ≤ b^g) rb (l.wide bp) (l.base b)
    (pow_pos (pow_pos bp g) 20) (l.divides b)
    (bridge_cap k (rootLen b) g) (low_cap f k (rootLen b) g)
    (central_cap f k (rootLen b) g) (high_cap f k g _ ht)
    (l.jumps (by omega) f k _) (e.2 _ hr) yp yu
    (fun _ sel => plenty l (by omega) dy hu hC hl den hp (e.1 t h) sel) ξ
  refine w.trans_eq ?_
  rw [l.total,Nat.cast_pow]

end Niceness.Audit.UpperLayout
#print axioms Niceness.Audit.UpperLayout.upper_estimate
