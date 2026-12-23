import UpperSlopeAux

/-!
# Simultaneous divisibility test for the paired windows

All coefficients except the constant share a denominator P. The
two-step inverse estimate for the upper cube first detects the
quadratic coefficient. After multiplying out this obstruction we
can apply the sharp linear estimate once more.
-/
noncomputable section
namespace Niceness.Audit.PairedSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 4000

variable {P q : ℕ} {X ε c : ℝ} {a r : ℤ} {S : Finset ℕ}

theorem detected (pp : 0<P) (z : NearInteger (q*((a:ℝ)/P)) ε)
    (e : ε * P < 1) : (P:ℤ) ∣ q*a := by
  obtain ⟨v,hv⟩ := z
  let m : ℤ := q*a-P*v
  have t : |(m:ℝ)|<1 := by
    rw [show (m:ℝ)=(q*((a:ℝ)/P)-v)*P by unfold m;push_cast;field_simp,
      abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)).trans_lt e
  have v0 : m=0 := by exact_mod_cast tiny_integer t
  exact ⟨v,sub_eq_zero.mp v0⟩

theorem simultaneous (hl : 1000≤X) (hp : X^500 ≤ P) (hs : S ⊆ range P)
    (hit : ∀ i ∈ S, NearInteger (quadratic (a/(P:ℝ)) (r/(P:ℝ)) c i) (2/X^300))
    (hd : (P:ℝ) ≤ X^22*S.card) :
    ∃ t : ℕ, 0<t ∧ (t:ℝ) ≤ X^163 ∧ (P:ℤ) ∣ t*a ∧ (P:ℤ) ∣ t*r := by
  have h : 100 ≤ X := by linarith
  have xp : 0<X := by linarith
  have pp : 0<P := Nat.cast_pos.mp ((pow_pos xp _).trans_le hp)
  obtain ⟨q,qp,qu,hq⟩ := crowded hl hp hs hit hd
  have qa := detected pp hq (by
    rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    have t : 1 ≤ (P:ℝ) := by exact_mod_cast pp
    have y := le_self_pow₀ t (by decide : (2:ℕ)≠0)
    linarith only [y,t,mul_le_mul_of_nonneg_right (bigpower h (by decide : 1 ≤ 24))
      (sq_nonneg (P:ℝ))])
  have lin (i : ℕ) (hi : i ∈ S) :
      NearInteger ((q*((r:ℝ)/P))*i+q*c) (2/X^160) := by
    obtain ⟨k,hk⟩ := hit i hi
    obtain ⟨v,hv⟩ := qa
    have e : q*((a:ℝ)/P) = v := by
      rw [← mul_div_assoc,div_eq_iff (by positivity),mul_comm (v:ℝ)]
      exact_mod_cast hv
    refine ⟨q*k-v*i^2,?_⟩
    rw [show (q*((r:ℝ)/P))*i+q*c-((q*k-v*i^2:ℤ):ℝ) =
      q*(quadratic (a/(P:ℝ)) (r/(P:ℝ)) c i-k) by unfold quadratic;push_cast;rw [← e];ring,
      abs_mul,Nat.abs_cast]
    exact (mul_le_mul qu hk (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have t : 128*(X^22)^2*(2/X^160)<1 := by
    field_simp
    linarith [grow h (by decide : 1≤116)]
  obtain ⟨u,up,uu,hu⟩ := sharp (bigpower h (by decide : 1≤22))
    ((absorb h (by norm_num : (4:ℝ)≤100) (by decide : 22<500)).trans hp)
    (by positivity) t.le hs hd lin
  have ud : (P:ℤ) ∣ (u*q:ℕ)*r := by
    apply detected pp _ (show (128*(X^22)^2*(2/X^160)/P)*P<1 by
      rwa [div_mul_cancel₀ _ (by positivity)])
    rwa [Nat.cast_mul,mul_assoc]
  refine ⟨u*q,by positivity,?_,?_,ud⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul uu qu (by positivity) (by positivity)).trans
    rw [mul_assoc,← pow_add]
    exact absorb h (by norm_num) (by decide)
  rw [Nat.cast_mul,mul_assoc]
  exact dvd_mul_of_dvd_right qa _

end Niceness.Audit.PairedSlope
