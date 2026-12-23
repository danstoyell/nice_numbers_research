import MiddleBand
import MiddlePositions

/-! The far-mask hypothesis is unconditional. -/
noncomputable section
namespace Niceness.Audit.Core
open Finset Real
open scoped Classical

theorem group (M : ℕ) (hM : 2 ≤ M) {q : ℝ} (hp : 0 < q) (hq : q < 1) :
    ∃ e : ℕ, 0 < e ∧ (q^e)^40*M ≤ 1 := by
  have m : (1:ℝ) < M := by exact_mod_cast hM
  obtain ⟨e,he⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/M by positivity) hq
  have em := (lt_div_iff₀ (by positivity : (0:ℝ)<M)).mp he
  have ep : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero,one_mul] at em
    linarith
  exact ⟨e,ep,(mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (pow_nonneg hp.le e) (pow_le_one₀ hp.le hq.le) (by decide : 40 ≠ (0:ℕ)))
    (Nat.cast_nonneg M)).trans em.le⟩

theorem actual_far : Circle.ActualFar := by
  intro ζ hζ
  obtain ⟨M,_,hM⟩ := arbitrarily_large order 0
  have hml := hM.1
  obtain ⟨q,hq,hqu,N,hN⟩ := common_far order hζ
  obtain ⟨e,he,hsmall⟩ := group M (by omega) hq hqu
  let d := divisor 10 e
  have dp : 0 < d := divisor_pos _ _
  let x := log M/(20*d)
  have lx := log_pos (by exact_mod_cast (by omega : 1 < M) : (1:ℝ) < M)
  have xp : 0 < x := by unfold x; positivity
  have hs : 20*d*x ≤ log M := by unfold x; rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨K,hK⟩ := small_log xp
  refine ⟨1/100,x,by norm_num,xp,M+K+N+100*d+50*(4*e+4*parts),?_⟩
  intro b hb hsize s u _hu hfar F hf T ht heq
  have big : 512 ≤ b := by omega
  let : NeZero b := ⟨by omega⟩
  by_cases hne : (Circle.band b s).Nonempty
  · obtain ⟨C,hC,hden,hgood⟩ := quarter hb big hne ht
    have h0 : 10*(4*e+4*parts) ≤ rootLen b := by unfold rootLen; omega
    refine band hM (by omega) (by decide) he (by change 100*d ≤ b; omega) h0 hb hq hqu.le
      (hN b (by omega)) hsmall xp hs (hK b (by omega) (by omega)) hf C hC hden ?_
    intro i hi
    obtain ⟨h₁,h₂⟩ := hgood i hi
    exact ⟨h₁,by rw [heq _ h₂]; exact hfar⟩
  · rw [Circle.bandSum, not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
    positivity

end Niceness.Audit.Core
#print axioms Niceness.Audit.Core.actual_far
