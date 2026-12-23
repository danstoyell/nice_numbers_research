import ManyStripPlan

/-! # A uniform bound for the number of nuisance windows, independent of target width -/
noncomputable section
namespace Niceness.Audit.StripLayout

variable {x : ℝ} {c L u d : ℕ}

theorem Plan.length (xp : 0<x) (xt : x<1) :
    ∃ c : ℕ, 0<c ∧ ∀ L ≥ c, Plan x L (L/c) ∧ L ≤ 2*c*(L/c) := by
  have rp : 0 < stripRadius x := by
    unfold stripRadius
    exact div_pos (lt_min xp (sub_pos.mpr xt)) (by norm_num)
  obtain ⟨c,hc⟩ := exists_nat_gt (9000 / stripRadius x)
  have cp : 0 < c := by exact_mod_cast lt_trans (by positivity : (0:ℝ)<9000/stripRadius x) hc
  refine ⟨c,cp,?_⟩
  intro L hl
  have up := Nat.div_pos hl cp
  refine ⟨⟨xp,xt,cp.trans_le hl,up,?_⟩,?_⟩
  · have e : (9000:ℝ) ≤ stripRadius x*c := by
      rw [mul_comm]
      exact ((div_lt_iff₀ rp).mp hc).le
    rw [step,Nat.cast_mul,Nat.cast_ofNat]
    apply le_trans (mul_le_mul_of_nonneg_right e (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le L c) rp.le
  have e := Nat.mul_le_mul_left c up
  have := Nat.mod_add_div L c
  have := Nat.mod_lt L cp
  rw [mul_assoc]
  omega

end Niceness.Audit.StripLayout
