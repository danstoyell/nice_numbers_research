import UpperAverage

/-! # Converting a small word norm into an exponentially small averaged bound -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {M D K R S H T s : ℕ} [NeZero K] [NeZero M] {τ E : ℝ}

def constant (s : ℕ) : ℝ :=
  (16:ℝ)^s * 512 + ((1 + (2:ℝ)^s * 4)^2 + (2:ℝ)^s * s)

theorem norm_factor (s : ℕ) (tp : 0 < τ) (tu : τ ≤ 1) {x : ℝ}
    (hx : 0 ≤ x) (hxt : x ≤ τ) :
    √((16/τ)^s) * (512 * x^(2^(s+1))) ≤ (16:ℝ)^s * 512 * τ := by
  have hq : 1 ≤ (16/τ)^s :=
    one_le_pow₀ ((le_div_iff₀ tp).mpr (by linarith))
  have hu : s+1 ≤ 2^(s+1) := (Nat.lt_two_pow_self).le
  have ht : x^(2^(s+1)) ≤ τ^(s+1) :=
    (pow_le_pow_left₀ hx hxt _).trans (pow_le_pow_of_le_one tp.le tu hu)
  calc
    _ ≤ (16/τ)^s * (512 * τ^(s+1)) :=
      mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
        (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [div_pow,pow_succ];field_simp

theorem mainCost_bound {f : ZMod K → ℂ} (tp : 0 < τ) (tu : τ ≤ 1)
    (he : 0 ≤ E) (hE : (K:ℝ)^2*E ≤ τ) (hv : Dual.gowersNorm (s+2) f ≤ τ) :
    mainCost s τ E f ≤ constant s * τ := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast NeZero.pos K
  have hu : 1 + (2:ℝ)^s * (4*K) ≤ (1 + (2:ℝ)^s * 4) * K := by linarith
  have hl : lossAE s (4*K) (4*K) E ≤ (1 + (2:ℝ)^s * 4)^2 * τ := by
    unfold lossAE
    rw [← mul_assoc, ← _root_.sq]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) he).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  rw [mainCost,constant,add_mul,add_mul, integrationAH]
  apply add_le_add (norm_factor s tp tu (norm_pos (by omega) _) hv)
  rw [← mul_assoc]
  exact add_le_add hl le_rfl

variable {f : ZMod K → ℂ}

theorem integrated {ι : Type} (I : Finset ι) (w : ι → ℝ) (u : ι → Family)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (rp : 0<R) (hd : M=K*D) (sp : 256≤S) (hp : 0<H)
    (tp : 0<τ) (tu : τ≤1) (ku : (K:ℝ)≤8*S^3*τ) (hs : 0<s) (he : 0≤E)
    (h : ∀ i ∈ I, Admissible M K R S H T s τ E (u i)) (hf : boundedAE f)
    (hE : (K:ℝ)^2*E ≤ τ) (hv : Dual.gowersNorm (s+2) f ≤ τ) :
    ∑ i ∈ I, w i * (∑ j ∈ range T, score M R s f (u i) j) ≤
      (∑ i ∈ I, w i) * (T * (constant s * τ)) +
      ∑ i ∈ I, w i * errorCost R H T τ (u i) := by
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  exact (along rp hd sp hp tp tu ku hs he (h i hi) hf).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mainCost_bound tp tu he hE hv)
      (by positivity)) le_rfl)

end Niceness.Audit.Upper
