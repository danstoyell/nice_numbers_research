import WeylDifference

/-!
# From many large correlations to a height contradiction

The final recurrence can be applied separately to either frequency, so
we never need to pay for a least common multiple of its two outputs.
-/

namespace Niceness.Audit.Weyl
open Finset JointHeight
open Niceness.C3 (turnZ)
noncomputable section
set_option maxRecDepth 4000

variable {K X α A₂ A₃ : ℝ} {k₂ k₃ : ℤ} {N B M : ℕ}

theorem height_from_hits {A T : ℝ} {k : ℤ} {j q z : ℕ} {S : Finset ℕ}
    (hk : 100 ≤ K) (hx : K^600 ≤ X) (ht : K^200 ≤ T)
    (hb : 0 < (B:ℝ)) (ha : 0 < A) (hm : K^50 ≤ M)
    (hsize : A*B^2 ≤ (N:ℝ)*T) (hlen : (N:ℝ) ≤ 2*M*B^2*K^8)
    (jp : 0 < j) (ju : j ≤ 3) (qp : 0 < q) (qu : (q:ℝ) ≤ K^21)
    (hs : S ⊆ range M) (hcard : (M:ℝ) ≤ K^25*S.card)
    (hit : ∀ i ∈ S, NearInteger (q*((j*(k:ℝ)/A)*((i:ℝ)-z))) (K^97/T)) :
    HeightBelow A k X := by
  have kp : 0 < K := by linarith
  have mp : 0 < (M:ℝ) := by linarith only [bigpower hk (by decide : 1 ≤ 50),hm]
  have tp : 0 < T := by linarith only [bigpower hk (by decide : 1 ≤ 200),ht]
  let x := q*(j*(k:ℝ)/A)
  have hits : ∀ i ∈ S, NearInteger (x*i+ -(x*z)) (K^97/T) := by
    intro i hi
    rw [← sub_eq_add_neg,← mul_sub,mul_assoc]
    exact hit i hi
  have err : (K^25)^4*(K^97/T) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one tp,← pow_mul,← pow_add]
    exact (grow hk (by decide : 25*4+97 ≤ 200)).trans ht
  obtain ⟨r,rp,ru,hr⟩ := recurrence (bigpower hk (by decide : 1 ≤ 25))
    (by rw [← pow_mul]; exact hm) (by positivity) err hs hcard hits
  have d : ((j*r*q:ℕ):ℝ) < X := by
    push_cast
    have u : (j:ℝ) ≤ 3 := by exact_mod_cast ju
    apply lt_of_le_of_lt (mul_le_mul (mul_le_mul u ru (by positivity) (by norm_num))
      qu (by positivity) (by positivity))
    have p := mul_lt_mul_of_pos_right (by linarith : 3 < K) (pow_pos kp 71)
    apply lt_of_lt_of_le _ ((grow hk (by decide : 72 ≤ 600)).trans hx)
    rw [← pow_mul,mul_assoc,← pow_add]
    exact p.trans_eq (pow_succ' K 71).symm
  have e : 2*K^197*K^8 < X := by
    rw [mul_assoc,← pow_add]
    apply lt_of_lt_of_le _ ((grow hk (by decide : 206 ≤ 600)).trans hx)
    rw [pow_succ' K 205]
    exact mul_lt_mul_of_pos_right (by linarith : 2 < K) (pow_pos kp 205)
  apply height_of_near ha (by positivity : 0 < j*r*q) d
    (scaled_error hb mp tp (by positivity) hsize hlen e)
  rw [← mul_div_assoc,← pow_mul,← pow_add,div_div,mul_comm T] at hr
  convert hr using 1
  unfold x
  push_cast
  ring

theorem no_large_shifts {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1)
    (hk : 100 ≤ K) (hx : K^600 ≤ X) (hn : K^200 ≤ N)
    (hb : 0 < (B:ℝ)) (h₂ : 0 < A₂) (h₃ : 0 < A₃) (hm : K^50 ≤ M)
    (hsize₂ : A₂*B^2 ≤ (N:ℝ)^2) (hsize₃ : A₃*B^2 ≤ (N:ℝ)^3)
    (hlen : (N:ℝ) ≤ 2*M*B^2*K^8) (hl : (B:ℝ)*M ≤ N)
    (hheight : ¬ HeightBelow A₂ k₂ X ∨ ¬ HeightBelow A₃ k₃ X)
    (h : (N:ℝ)*M ≤ 2*K * ‖∑ n ∈ range N, w n * ∑ i ∈ range M,
      turnZ (phase B α A₂ A₃ k₂ k₃ (n+B*i))‖) : False := by
  have np : 0 < (N:ℝ) := by linarith only [bigpower hk (by decide : 1 ≤ 200),hn]
  have mp : 0 < (M:ℝ) := by linarith only [bigpower hk (by decide : 1 ≤ 50),hm]
  obtain ⟨z,hz,S,hs,hcard,corr⟩ := many_correlations
    (fun n i => phase B α A₂ A₃ k₂ k₃ (n+B*i)) w hw hk np mp h
  obtain ⟨q,qp,qu,T,ht,ts,hit⟩ := common_multiplier hk hcard
    (fun i hi => pair_detect hk hn hl (hs hi) hz hb h₂ h₃ (corr i hi)) mp
  rcases hheight with e|e
  · apply e
    apply height_from_hits (j:=2) (z:=z) hk hx hn hb h₂ hm
      (by simpa [sq] using hsize₂) hlen (by decide) (by decide) qp qu (ht.trans hs) ts
    intro i hi
    simpa only [Nat.cast_ofNat] using (hit i hi).2.2.1
  apply e
  have hn' : K^200 ≤ (N:ℝ)^2 := hn.trans (le_self_pow₀
    (by linarith only [hn,bigpower hk (by decide : 1 ≤ 200)]) (by decide))
  apply height_from_hits (j:=3) (z:=z) hk hx hn' hb h₃ hm
    (by rw [← pow_succ']; exact hsize₃) hlen (by decide) (by decide) qp qu (ht.trans hs) ts
  intro i hi
  simpa only [Nat.cast_ofNat] using (hit i hi).2.2.2

end
end Niceness.Audit.Weyl
