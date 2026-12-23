import ParticleMean

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3 AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
variable {R H : ℕ} {F G : ℤ → ℂ}

def gap (R : ℕ) (F G : ℤ → ℂ) := ∑ z ∈ range R, ‖F z-G z‖

theorem translate (hf : unitAE F) (hg : unitAE G) (R : ℕ)
    {h : ℤ} (hh : |h| ≤ H) :
    ∑ z ∈ range R, ‖F (z+h)-G (z+h)‖ ≤ gap R F G + 4*H := by
  let w := fun z => ‖F z-G z‖/2
  have he : ∀ z, ‖(w z:ℂ)‖ ≤ 1 := by
    intro z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w z by unfold w; positivity)]
    unfold w
    linarith [norm_sub_le (F z) (G z),hf z,hg z]
  have t := shift_signedAD (fun z => (w z:ℂ)) he R h
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at t
  have e : (h.natAbs:ℝ) ≤ H := by exact_mod_cast (show h.natAbs ≤ H by rw [← Int.ofNat_le,Int.natCast_natAbs];exact hh)
  unfold w at t
  simp only [div_eq_mul_inv,← sum_mul] at t
  unfold gap
  linarith [(abs_le.mp t).1]

theorem mul_change {a b c d : ℂ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖+‖b-d‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c*b) _).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
    (mul_le_of_le_one_left (norm_nonneg _) hc)

theorem pair_gap (hf : unitAE F) (hg : unitAE G) (R : ℕ)
    {h k : ℤ} (hh : |h| ≤ H) (hk : |k| ≤ H) :
    gap R (pairAE (h,k) F) (pairAE (h,k) G) ≤ 2*(gap R F G + 4*H) := by
  rw [two_mul]
  apply le_trans _ (add_le_add (translate hf hg R hh) (translate hf hg R hk))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  simp only [pairAE]
  refine (mul_change (by simpa using hf (z+k) : ‖conj (F (z+k))‖ ≤ 1) (hg _)).trans_eq ?_
  rw [← map_sub,RCLike.norm_conj]

theorem base_gap (R : ℕ) (α : ℝ) (a : ℤ) (F G : ℤ → ℂ) :
    Progression.freq R α a F ≤ Progression.freq R α a G + gap R F G/R := by
  unfold Progression.freq
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [add_comm]
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add_left
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub,norm_mul,turn_norm,one_mul]

end Niceness.Audit.Particle
