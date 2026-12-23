import ParticleProduct

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {b U R P s n H J : ℕ} {f : I → ℕ → ℂ}
    {X : ℕ → I → ℤ → ℝ} {S : Finset ℕ} {D : ℝ}

def Edges (U R P : ℕ) (S : Finset ℕ) (X : ℕ → I → ℤ → ℝ) :=
  ∀ i, ∑ x ∈ S, ∑ z ∈ range R, boundary U (X x i z) ≤ (P:ℝ)*(1024*(1/(U:ℝ))*R)

theorem global_gap (bp : 0<b) (bu : b ≤ U) (hf : ∀ i j, ‖f i j‖ ≤ 1)
    (hs : S.card ≤ P) (hc : Edges U R P S X) :
    ∑ x ∈ S, gap R (rawGroup b f (X x)) (smoothGroup (U^4) b f (X x)) ≤
      (P:ℝ)*(Fintype.card I*(2098*(1/(U:ℝ))*R)) := by
  apply (sum_le_sum (fun x _ => group_error bp bu hf R (X x))).trans
  rw [sum_comm]
  apply le_trans (b:=∑ _i : I, (P:ℝ)*(2098*(1/(U:ℝ))*R))
  · apply sum_le_sum
    intro i _
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range]
    have t := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hs)
      (show 0 ≤ (R:ℝ)*(50/U) by positivity)
    have h := hc i
    simp only [div_eq_mul_inv] at h t ⊢
    linarith only [h,t]
  rw [sum_const,nsmul_eq_mul,card_univ]; exact le_of_eq (by ring)

def loss (n H R U m P : ℕ) :=
  2^n*(P:ℝ)*(m*(2098*(1/(U:ℝ))*R)+8*H)/R

theorem transfer (bp : 0<b) (bu : b ≤ U) (hf : ∀ i j, ‖f i j‖ ≤ 1)
    (hs : S.card ≤ P) (hc : Edges U R P S X) (α : ℕ → ℝ)
    (ps : ℕ → List LawAE) (hl : ∀ x ∈ S, (ps x).length = n)
    (hh : ∀ x ∈ S, Steps H (ps x)) (a : ℤ)
    (ht : ∑ x ∈ S, sparse R (α x) a (ps x) (smoothGroup (U^4) b f (X x)) ≤ D) :
    ∑ x ∈ S, sparse R (α x) a (ps x) (rawGroup b f (X x)) ≤
      D + loss n H R U (Fintype.card I) P := by
  have h (x) (hx : x ∈ S) := compare R (α x) a (raw_cap hf b (X x))
    (soft_cap hf bp (bp.trans_le bu) (X x)) (hh x hx)
  apply (sum_le_sum h).trans
  rw [sum_add_distrib]
  apply add_le_add ht
  apply le_trans (b:=∑ x ∈ S, (2:ℝ)^n*(gap R (rawGroup b f (X x))
    (smoothGroup (U^4) b f (X x)) + 8*H)/R)
  · exact le_of_eq (sum_congr rfl (fun x hx => by rw [hl x hx]))
  unfold loss
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc ((2:ℝ)^n) (P:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add (P:ℝ),mul_assoc (S.card:ℝ)]
  exact add_le_add (global_gap bp bu hf hs hc)
    (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr hs) (by positivity : 0 ≤ 8*(H:ℝ)))

end Niceness.Audit.Particle
