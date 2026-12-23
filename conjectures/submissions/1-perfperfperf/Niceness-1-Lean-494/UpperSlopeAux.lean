import UpperSlopeFamily
import AuxSlopes

/-!
# Interfaces to the discrete shift and rectangle estimates

A good test point gives the exact alternatives expected by section14AF.
The two-lift tests also give the hypotheses of discAG. Neither result
requires a period test on a nuisance alone.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {X α β : ℝ} {H S K W M R : ℕ}

theorem integer_size (sx : (S:ℝ) ≤ X) {j : ℤ} (h : j.natAbs ≤ S^10) :
    |(j:ℝ)| ≤ X^10 := by
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) sx 10)
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h

theorem Regular.alternatives (reg : Regular X K W α β)
    (sp : 0 < S) (sx : (S:ℝ) ≤ X) (wp : 0 < W)
    (enough : 3*X^300*S^20 ≤ H) :
    alternativesAF H S K W α β := by
  have xp : 0 < X := lt_of_lt_of_le (by exact_mod_cast sp) sx
  have dir (a s : ℤ) (ap : a ≠ 0) (au : a.natAbs ≤ S^10) (su : s.natAbs ≤ S^10)
      (ne : ¬ Allowed K W α β a s) : dirAC H (a*α+s*β) ≤ (H:ℝ)/S^20 := by
    have bx := in_box.mpr ⟨ap,integer_size sx au,integer_size sx su⟩
    exact (direction xp (z:=a*α+s*β) (fun h => reg a s bx ⟨h,ne⟩) H).trans
      ((le_div_iff₀ (by positivity)).mpr enough)
  have nz : α ≠ 0 := by
    intro e
    have t : (1,0) ∈ Box X := by
      apply in_box.mpr
      refine ⟨by decide,integer_size sx ?_,integer_size sx ?_⟩
      · exact (show 0 < S^10 by positivity)
      · exact Nat.zero_le _
    apply reg 1 0 t
    refine ⟨⟨0,by simp [e]; positivity⟩,?_⟩
    rintro (⟨d,_,_,h⟩|⟨d,u,_,h⟩)
    · simp at h
    simp at h
    omega
  by_cases lo : ∃ d : ℕ, K ∣ d ∧ β = d*α
  · obtain ⟨d,hd,e⟩ := lo
    refine Or.inr (Or.inl ⟨d,hd,?_⟩)
    intro a s ap au su ne
    apply dir a s ap au su
    rintro (⟨n,_,en,r⟩|⟨n,_,en,r⟩)
    · have dn : d=n := by
        exact_mod_cast mul_right_cancel₀ nz (e.symm.trans en)
      apply ne
      rw [dn,mul_comm (n:ℤ) s]
      exact r
    have nd : (n:ℤ)*d=1 := by
      rw [e,← mul_assoc] at en
      exact_mod_cast mul_right_cancel₀ nz (en.symm.trans (one_mul α).symm)
    apply ne
    linear_combination (d:ℤ)*r - (a:ℤ)*nd
  by_cases up : ∃ d : ℕ, W ≤ d ∧ α = d*β
  · obtain ⟨d,hd,e⟩ := up
    have bn : β ≠ 0 := by intro hb; exact nz (by rw [e,hb,mul_zero])
    refine Or.inr (Or.inr ⟨d,hd,⟨0,by simpa using e⟩,?_⟩)
    intro a s ap au su ne
    apply dir a s ap au su
    rintro (⟨n,u,en,_⟩|⟨n,_,en,r⟩)
    · exact lo ⟨n,u,en⟩
    have dn : d=n := by exact_mod_cast mul_right_cancel₀ bn (e.symm.trans en)
    apply ne
    rw [dn,mul_comm (n:ℤ) a]
    exact r
  left
  intro a s ap au su _
  apply dir a s ap au su
  rintro (⟨n,u,en,_⟩|⟨n,u,en,_⟩)
  · exact lo ⟨n,u,en⟩
  exact up ⟨n,u,en⟩

theorem Regular.shift_law [NeZero K] {τ : ℝ} (reg : Regular X K W α β)
    (sp : 256 ≤ S) (sx : (S:ℝ) ≤ X) (wp : 0<W) (hp : 0<H)
    (enough : 3*X^300*S^20 ≤ H) (tp : 0<τ) (tu : τ≤1)
    (k : (K:ℝ) ≤ 8*S^3*τ) (w : (W:ℝ) ≤ 8*S^3*τ) :
    ∃ q : LinkAE (ZMod K), readyAF H α β (min (τ/(16*K)) (τ/(2*W))) (τ/W) q ∧
      q.D ≤ 16/τ :=
  section14AF tp tu wp sp hp k w (reg.alternatives (by omega) sx wp enough)

theorem Plain.rectangle [NeZero M] {A B : ℤ}
    (reg : Plain X (A/(M:ℝ)) (B/(M:ℝ))) (rev : Plain X (B/(M:ℝ)) (A/(M:ℝ)))
    (sp : 0<S) (sx : (S:ℝ) ≤ X) (sm : S^10 ≤ M) (rp : 0 < R)
    (enough : 3*X^300*S^24 ≤ R) :
    discAE R (slopeAF M A) (slopeAF M B) (cyclicAE M) (cyclicAE M) (264/(S:ℝ)^4) := by
  have xp : 0 < X := lt_of_lt_of_le (by exact_mod_cast sp) sx
  have h : jointAG R M (S^10) (fun i => (slopeAF M A i).val)
      (fun i => (slopeAF M B i).val) (3*X^300) := by
    apply joint_of_dirAG A B _ _ (slope_modAG A) (slope_modAG B)
    intro r j hr hj hz
    have ru := integer_size sx (j:=r) (by
      have a := hr.le; rw [← Int.natCast_natAbs] at a; exact_mod_cast a)
    have ju := integer_size sx (j:=j) (by
      have a := hj.le; rw [← Int.natCast_natAbs] at a; exact_mod_cast a)
    rcases hz with nz|nz
    · exact direction xp (reg r j (in_box.mpr ⟨nz,ru,ju⟩)) R
    rw [add_comm]
    exact direction xp (rev j r (in_box.mpr ⟨nz,ju,ru⟩)) R
  obtain ⟨dp,l,u⟩ := padAG (S^4) M (by positivity)
    ((Nat.pow_le_pow_right sp (by decide : 4 ≤ 10)).trans sm)
  have t := discAG (slopeAF M A) (slopeAF M B) rp (by positivity) sm dp (by positivity) h
  intro i hi j hj
  apply (t i hi j hj).trans
  rw [← Nat.cast_pow]
  apply rect_rateAG rp (by positivity) (NeZero.pos M) dp
    (by rw [← pow_mul];exact Nat.pow_le_pow_right sp (by decide)) l u (by positivity)
  push_cast
  linarith only [enough]

end
end Niceness.Audit.UpperSlope
