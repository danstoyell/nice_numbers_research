import ManyPaired
import ParticleMean

/-! # Matching the smoothed cubic digit terms to the paired frequency estimate -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Progression AuxNiceness.C3.Cost.Mid Particle
open scoped Classical

variable {I : Type} [Fintype I] {K F U J M : ℝ} {b n P Q R j : ℕ} {a : ℤ}
    {u D : I → ℝ} {ps : ℕ → List LawAE} {S : Finset ℕ}

def indexPath (n : ℕ) (p : List LawAE) (w : Path n) : Path p.length :=
  if h : p.length = n then h.symm ▸ w else fun _ => false

theorem index_offset {p : List LawAE} (h : p.length = n) (w : Path n) (us : List ShiftAE) :
    offset (indexPath n p w) us = offset w us := by
  subst n
  simp [indexPath]

def particleCoeff (b : ℕ) (k : Path n × I → ℤ) (D : I → ℝ) (i : Path n × I) :=
  (k i:ℝ)/(D i.2*b)

theorem particle_mass (hP : 0 < (P:ℝ)) (hD : ∀ i, (P:ℝ)^2 ≤ D i*b)
    {k : Path n × I → ℤ} (hM : ∀ i, |(k i:ℝ)| ≤ M)
    (hF : ((2^n*Fintype.card I:ℕ):ℝ)*M ≤ F) :
    (∑ i, |particleCoeff b k D i|) ≤ F/(P:ℝ)^2 := by
  apply le_trans (b := ∑ _ : Path n × I, M/(P:ℝ)^2)
  · apply sum_le_sum
    intro i _
    have hp : 0 < D i.2*b := (sq_pos_of_pos hP).trans_le (hD i.2)
    rw [particleCoeff,abs_div,abs_of_pos hp]
    exact div_le_div₀ ((abs_nonneg _).trans (hM i)) (hM i) (by positivity) (hD _)
  · rw [sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [Progression.Path,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hF

set_option maxHeartbeats 600000 in
theorem particle_eq {X : ℕ → I → ℤ → ℝ} {x : ℕ}
    (hl : (ps x).length = n) (hX : ∀ i z,
      X x i z = ((x:ℝ)+u i + (P:ℝ)*(z:ℝ))^3 / D i)
    (b R : ℕ) (α : ℝ) (a : ℤ) (k : Path n × I → ℤ) :
    pathAvg (ps x) (single b R α a (X x) k) =
      integrated R ((a:ℝ)*α) P (fun i => (x:ℝ)+u i.2) 0 (particleCoeff b k D)
        (ps x) (fun i => indexPath n (ps x) i.1) := by
  unfold integrated
  apply congrArg (pathAvg (ps x))
  funext us
  unfold single sparseMean
  apply congrArg (fun t : ℂ => ‖t‖/R)
  apply sum_congr rfl
  intro z _
  apply congrArg Niceness.C3.turnZ
  unfold sparsePhase
  apply congrArg (fun t : ℝ => a*α*z+t)
  unfold Particle.phase
  apply sum_congr rfl
  intro i _
  simp only [hX,index_offset hl,Pi.zero_apply,zero_mul,zero_add,Int.cast_add,Int.cast_natCast,
    particleCoeff,div_eq_mul_inv,mul_inv_rev]
  ring

end Niceness.Audit.Many
