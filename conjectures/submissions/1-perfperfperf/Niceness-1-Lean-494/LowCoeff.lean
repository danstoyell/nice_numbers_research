import CutTransform
noncomputable section
namespace Niceness.SparseWork
open Finset Real C3 Audit.Joint
open scoped ComplexConjugate
variable {b a m k : ℕ} {p : Params}

theorem fourier_digits (f : Masks) (k : ℕ) :
    fourierAL (b^m) (digitsAJ b m f) k = sampleAK b m f ((k:ℝ)/b^m) := by
  simp only [fourierAL,sampleAK,Nat.cast_pow]

theorem projected_coeff (hb : 0 < b) (f : Masks) (k : ℕ) (Θ : Finset ℝ) :
    fourierAL (b^(a+m+a)) (projectedAL Θ b a m f) k =
      let x := (k:ℝ)/b^(a+m+a)
      ends b a m f x * ∑ u ∈ Θ, sampleAK b m (fun i => f (a+i)) u *
        echo (b^m) u (x*b^a) := by
  let x := (k:ℝ)/b^(a+m+a)
  let g := fun i => f (a+i)
  have hu : fourierAL (b^(a+m+a)) (projectedAL Θ b a m f) k =
      ∑ u ∈ Θ, sampleAK b m g u * sampleAK b (a+m+a) (toneAL b a m f u) x := by
    rw [projected_eqAL]
    simp_rw [show ∀ u, sampleAK b (a+m+a) (toneAL b a m f u) x =
      fourierAL (b^(a+m+a)) (digitsAJ b (a+m+a) (toneAL b a m f u)) k from
      fun u => (fourier_digits _ _).symm]
    simp only [fourierAL,div_eq_mul_inv,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold g
    ring
  rw [hu]
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [tone_extract hb]
  unfold g x
  ring

theorem restore_coeff (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (hh : height p b ≤ b^a)
    (hk : k ∈ smallAL (b^(a+m+a)) (height p b)) {f : Masks} (hc : cap b f) :
    ‖fourierAL (b^(a+m+a)) (digitsAJ b (a+m+a) f) k -
      fourierAL (b^(a+m+a)) (projectedAL (spectrum p b) b a m f) k‖ ≤
      loss (height p b) (b^a) (b^m) := by
  have hb' : 0 < b := by omega
  let g := fun i => f (a+i)
  have hg : cap b g := fun i => hc (a+i)
  have h := restore hf (pow_pos hb' m) (small_near hf hb hh hk)
    (digitsAJ b m g) (fun i _ => cap_digits hb' hg m i)
  rw [fourier_digits,sample_ends hb',projected_coeff hb']
  dsimp only
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ends_cap hb' hc _ _ _)).trans h

end Niceness.SparseWork
