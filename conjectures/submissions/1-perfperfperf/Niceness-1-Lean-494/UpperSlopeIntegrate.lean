import UpperSlopeComplete

/-!
# Summing the two-lift estimates over one cell

All direction counts and both boundary costs have explicit coefficients.
-/
namespace Niceness.Audit.UpperSlope
open Finset Upper AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {τ : ℝ} {R W P Q K s S H D p : ℕ}

def coefficient (s : ℕ) : ℝ :=
  2*(Upper.constant s + (s+2:ℝ)*9) + (2:ℝ)^s * 4 * (2*(s*(1+2*(s:ℝ))) + 1536*s)

def Controlled (z : ∀ y : ℕ, Blocks P Q K s (↑(p+y:ℕ))) (ω : ℕ → ℝ)
    (R W : ℕ) (τ : ℝ) : Prop :=
  ∀ u, ∀ i ∈ range (R^20), ∀ j ∈ range (R^20),
    (∑ y ∈ range W, ω y * (((cutsAD ((z y).block u i j) τ R 0).card:ℝ))) ≤
    R * (1536*τ*W)

theorem cut_sum (z : ∀ y : ℕ, Blocks P Q K s (↑(p+y:ℕ))) (ω : ℕ → ℝ)
    (h : Controlled z ω R W τ) :
    (∑ y ∈ range W, ω y * (z y).cuts R τ) ≤
    ((R^20:ℕ):ℝ)^2 * (s * (R*(1536*τ*W))) := by
  simp only [Blocks.cuts,Upper.cuts,List.map_ofFn,List.sum_ofFn,Function.comp_apply,mul_sum]
  rw [sum_comm,pow_two,mul_assoc ((R^20:ℕ):ℝ),← nsmul_eq_mul,← card_range (R^20),← sum_const,card_range]
  apply sum_le_sum
  intro j hj
  rw [sum_comm,← nsmul_eq_mul,← card_range (R^20),← sum_const,card_range]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun u _ => h u i hi j hj)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem combine {ω B C : ℕ → ℝ} {T : ℕ} (rp : 0<R) (tp : 0<τ)
    (n : ∀ y, 0 ≤ ω y) (mass : ∑ y ∈ range W, ω y ≤ 2*W)
    (c : (∑ y ∈ range W, ω y * C y) ≤ (T:ℝ)^2 * (s * (R*(1536*τ*W))))
    (u : ∀ y ∈ range W, B y ≤ (T:ℝ)^2 * ((Upper.constant s + (s+2:ℝ)*9) * τ)
        + (2:ℝ)^s * (4*((T:ℝ)^2*ends s H 0 + C y)/R))
    (e : (H:ℝ) ≤ τ * R) :
    (∑ y ∈ range W, ω y * B y) ≤ W * (T:ℝ)^2 * (coefficient s * τ) := by
  let a := (T:ℝ)^2 * ((Upper.constant s + (s+2:ℝ)*9)*τ)
  let b := (2:ℝ)^s * 4 / R
  let d := (T:ℝ)^2 * ends s H 0
  have hp : 0 ≤ b := by unfold b; positivity
  have ap : 0 ≤ a := by unfold a Upper.constant;positivity
  have dp : 0 ≤ d := by unfold d ends;positivity
  have x (y : ℕ) (hy : y ∈ range W) :
      ω y * B y ≤ ω y * (a+b*d) + b*(ω y * C y) :=
    (mul_le_mul_of_nonneg_left (u y hy) (n y)).trans_eq (by unfold a b d; ring)
  apply (sum_le_sum x).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_right mass (show 0 ≤ a+b*d by positivity))
    (mul_le_mul_of_nonneg_left c hp)).trans
  have eu : ends s H 0 ≤ (s*(1+2*(s:ℝ)))*(τ*R) := by
    unfold ends
    push_cast
    exact (le_of_eq (by ring : (s:ℝ)*(H+2*(0+s*(H:ℝ))) = s*(1+2*(s:ℝ))*H)).trans
      (mul_le_mul_of_nonneg_left e (by positivity))
  apply le_trans (b:=2*W*(a+b*((T:ℝ)^2*(s*(1+2*(s:ℝ))*(τ*R)))) +
    b*((T:ℝ)^2*(s*(R*(1536*τ*W)))))
  · unfold d
    gcongr
  unfold a b coefficient
  apply le_of_eq
  field_simp
  ring

end
end Niceness.Audit.UpperSlope
