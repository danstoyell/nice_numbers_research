import CarryCauchy
import CarryGrid

/-! # Each grid cell tests the mixed cube with an untouched top mask -/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s b J : ℕ} [NeZero b] [NeZero J]

def bucket (K : Face s → Fin J) (f : Fin b → ℂ) (c : State s) :=
  𝔼 w, if key J w = K then one f c w else 0

open Fin.NatCast in
theorem bucket_le (hs : 2 ≤ s) (K : Face s → Fin J) {f : Fin b → ℂ}
    (hf : Contour.Bounded f) (c : State s) :
    ‖bucket K f c‖ ≤ Dual.gowersNorm s f := by
  by_cases ht : K univ = 0
  · let test := fun (A : Face s) (x : Fin b) => (if A = univ then 0 else bin J x) = K A
    let g := fun (A : Face s) (x : Fin b) =>
      if test A x then f (x+(c A : Fin b)) else 0
    have hg : ∀ A, Contour.Bounded (g A) := by
      intro A x
      unfold g
      split
      · exact hf _
      · simp
    have htop : g univ = shift (c univ : Fin b) f := by
      funext x
      simp [g, test,ht,shift]
    have hm := mixed_draw (by omega) g hg (0 : State s)
    rw [htop,norm_shift] at hm
    refine le_trans (le_of_eq (congrArg norm ?_)) hm
    apply expect_congr rfl
    intro w _
    have ht' (A : Face s) : test A (digit w 0 A) ↔ key J w A = K A := Iff.rfl
    split
    · rename_i he
      apply prod_congr rfl
      intro A _
      unfold g
      rw [ite_eq_left (show test A (digit w 0 A) from
        (ht' A).mpr (congrFun he A))]
      simp only [digit_eq, Pi.zero_apply,Nat.cast_zero,add_zero]
    · rename_i he
      obtain ⟨A,hA⟩ := Function.ne_iff.mp he
      symm
      apply prod_eq_zero (mem_univ A)
      simp only [g,ht',hA,↓reduceIte,signed]
      split <;> simp
  · have hn (w : Draw s b) : key J w ≠ K := fun h =>
      ht (by simpa [key] using congrFun h.symm univ)
    simp only [bucket,hn,↓reduceIte,Fintype.expect_const,norm_zero]
    exact Real.rpow_nonneg (Dual.cubePower_nonneg (by omega) _) _

def approx (J : ℕ) [NeZero J] (f : Fin b → ℂ) (v : (Face s → Fin J) → ℂ) (c : State s) :=
  𝔼 w, one f c w * v (key J w)

theorem approx_sum (f : Fin b → ℂ) (v : (Face s → Fin J) → ℂ) (c : State s) :
    approx J f v c = ∑ K, bucket K f c * v K := by
  simp only [bucket,expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro w _
  simp [ite_mul]

theorem approx_le (hs : 2 ≤ s) {f : Fin b → ℂ} (hf : Contour.Bounded f)
    {v : (Face s → Fin J) → ℂ} (hv : ∀ K, ‖v K‖ ≤ 1) (c : State s) :
    ‖approx J f v c‖ ≤ (J:ℝ)^(2^s) * Dual.gowersNorm s f := by
  rw [approx_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _K : Face s → Fin J, Dual.gowersNorm s f := by
      apply sum_le_sum
      intro K _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hv _)).trans (bucket_le hs K hf c)
    _ = _ := by simp [Face]

end Niceness.Audit.Carry
