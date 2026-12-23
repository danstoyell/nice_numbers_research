import ProgressionSparse
import AuxSlopes

/-! # Harmonics for nonnegative projections of the sparse product -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate Classical

variable {R J M : ℕ} {α E : ℝ} {d : ℕ} {F : ℤ → ℂ} {c : ℂ}

def project (c : ℂ) (F : ℤ → ℂ) (z : ℕ) := 2+2*(c*F z).re

theorem project_bound (hc : ‖c‖ ≤ 1) (hf : unitAE F) (z : ℕ) :
    0 ≤ project c F z ∧ project c F z ≤ 4 := by
  have hu := Complex.abs_re_le_norm (c * F z)
  rw [norm_mul] at hu
  have hr := abs_le.mp (hu.trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans (hf z)))
  unfold project
  constructor <;> linarith

theorem project_expand (c : ℂ) (F : ℤ → ℂ) (z : ℕ) :
    (project c F z:ℂ) = 2 + c*F z + conj (c*F z) := by
  unfold project
  rw [add_assoc,Complex.add_conj]
  push_cast
  ring

def Clean (R J : ℕ) (α E : ℝ) :=
  ∀ d : ℕ, 0<d → d<J → dirAC R (d*α) ≤ R*E

def sumFreq (R J : ℕ) (α : ℝ) (F : ℤ → ℂ) := ∑ a ∈ modes J, freq R α a F

theorem sumFreq_pos (R J : ℕ) (α : ℝ) (F : ℤ → ℂ) :
    0 ≤ sumFreq R J α F := by unfold sumFreq freq; positivity

theorem mode_bound (rp : 0 < R) {a : ℤ} (ha : a ∈ modes J) :
    ‖∑ z ∈ range R, turnZ (a*α*z) * F z‖ ≤ R * sumFreq R J α F := by
  rw [←div_le_iff₀' (by positivity : (0:ℝ)<R)]
  exact single_le_sum (f:=fun a => freq R α a F) (fun _ _ => by unfold freq; positivity) ha

theorem project_mode (rp : 0 < R) (clean : Clean R J α E)
    (hc : ‖c‖ ≤ 1) (dp : 0 < d) (du : d < J) :
    ‖∑ z ∈ range R, (project c F z:ℂ) * turnZ (d*(α*z))‖ ≤
      2*R*(E + sumFreq R J α F) := by
  have hm : (d:ℤ) ∈ modes J ∧ -(d:ℤ) ∈ modes J := by
    simp only [modes,mem_erase,mem_Ioc]
    omega
  have a := mode_bound (α:=α) (F:=F) rp hm.1
  have b := mode_bound (α:=α) (F:=F) rp hm.2
  have v := clean d dp du
  let T := fun a : ℤ => ∑ z ∈ range R, turnZ (a*α*z)*F z
  let U := ∑ z ∈ range R, turnZ (z*(d*α))
  have e : (∑ z ∈ range R, (project c F z:ℂ) * turnZ (d*(α*z))) =
      2*U + c*T d + conj (c*T (-(d:ℤ))) := by
    unfold U T
    rw [mul_sum,mul_sum,mul_sum,map_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [project_expand,map_mul,map_mul,map_mul,←turn_neg]
    push_cast
    rw [show -(-((d:ℝ))*α*z)=(d:ℝ)*(α*z) by ring,
      show (z:ℝ)*(d*α)=d*(α*z) by ring,mul_assoc (d:ℝ) α]
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,norm_mul,Complex.norm_ofNat]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2))
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans a))
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans b)).trans_eq (by ring)

variable [NeZero M]

theorem mod_phase (X : ℤ) (z : ℕ) :
    ∃ p : ℤ, ((X:ℝ)/M)*z=(slopeAF M X z).val/(M:ℝ)+p := by
  let y := slopeAF M X z
  have e : (M:ℤ) ∣ z*X-(y.val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [y,slopeAF]
  obtain ⟨p,hp⟩ := e
  have mp := NeZero.pos M
  have a : (z:ℝ)*X-y.val = M*(p:ℝ) := by exact_mod_cast hp
  exact ⟨p,by field_simp; unfold y at a; linarith⟩

end Niceness.Audit.Progression
