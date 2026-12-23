import MiddleUniform

noncomputable section
namespace Niceness.Audit.Core
open Finset Real
open scoped Classical

theorem choose_c {lam : ℝ} (hl : 0 < lam) :
    ∃ c : ℕ, 0 < c ∧ ∀ b h : ℕ, lam*b ≤ h → rootLen b ≤ c*h := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/lam)
  have cp := lt_trans (by positivity : (0:ℝ)<1/lam) hc
  refine ⟨c,by exact_mod_cast cp,?_⟩
  intro b h hb
  have u := (div_lt_iff₀ hl).mp hc
  have e : (b:ℝ) ≤ c*h := by
    nlinarith [mul_le_mul_of_nonneg_left hb cp.le,
      mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg b)]
  exact le_trans (by unfold rootLen;omega : rootLen b ≤ b) (by exact_mod_cast e)

theorem prior : Many.Prior middle order := by
  intro lam x hlam hx
  obtain ⟨c,hc,hden⟩ := choose_c hlam
  let D := divisor c 1
  have dp : 0 < D := divisor_pos _ _
  obtain ⟨M,hu,hM⟩ := arbitrarily_large order (exp (20*D*x))
  have mp := hM.1
  have m1 : (1:ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hm : 20*D*x ≤ log M := (le_log_iff_exp_le (by positivity)).mpr hu
  let q : ℝ := 1/M
  have hq : 0 < q := by unfold q; positivity
  have hqu : q < 1 := (div_lt_one (by positivity)).mpr m1
  have he : (q^1)^40*M ≤ 1 := by
    rw [pow_one]
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hq.le hqu.le (by decide : 40 ≠ (0:ℕ))) (Nat.cast_nonneg M))
    unfold q
    rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨δ,hd,N,hN⟩ := common_uniform order hq hqu
  obtain ⟨K,hK⟩ := small_log hx
  refine ⟨δ,hd,N+M+K+100*D+5*(c*(4*1+4*parts)),?_⟩
  intro b hf hb inst s F hF S hS hs
  obtain ⟨C,hC,hcard,hgood⟩ := positions (F := F) (P := Circle.Uniform order δ) hs
  rw [hcard] at hS
  exact band hM (by omega) hc (by decide : 0 < 1) (by change 100*D ≤ b;omega)
    (by unfold rootLen;omega) hf hq hqu.le (hN b (by omega)) he hx hm
    (hK b (by omega) (by omega)) hF C hC (hden b _ hS) hgood

end Niceness.Audit.Core
#print axioms Niceness.Audit.Core.prior
