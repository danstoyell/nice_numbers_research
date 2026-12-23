import ProgressionMass

/-! # Rates for the target frequency cutoff and sparse remainder -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset Real AuxNiceness.C3.Cost.Mid

variable {R M K H J G : ℕ} {E τ ε ζ : ℝ}

theorem target_rate (n : ℕ) (tp : 0 < τ) (tu : τ ≤ 1) (e : ε ≤ τ*(τ/64)^n) :
    √((64/τ)^n) * (512*ε) ≤ 512*τ := by
  have a : (1:ℝ) ≤ 64/τ := by rw [le_div_iff₀ tp]; linarith
  have b : √((64/τ)^n) ≤ (64/τ)^n :=
    (Real.sqrt_le_left (by positivity)).mpr (by
      rw [pow_two]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ a))
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤512)) (sqrt_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
  rw [show (64/τ)^n*(512*(τ*(τ/64)^n)) =
    512*τ*((64/τ)^n*(τ/64)^n) by ring,←mul_pow,show 64/τ*(τ/64)=1 by field_simp,
    one_pow,mul_one]

theorem drift_rate (kp : 0 < K) (gp : 0 < G) (split : M=K^2*G) (cut : J=K^4)
    (e : E ≤ 1/(K:ℝ)^8) (z : ζ ≤ 1/(K:ℝ)^8) :
    drift M J G E + 2*J*ζ ≤ 204/(K:ℝ)^2 := by
  apply le_trans (b:=drift M J G (1/(K:ℝ)^8) + 2*J*(1/(K:ℝ)^8))
  · unfold drift
    gcongr
  rw [split,cut]
  unfold drift
  push_cast
  field_simp
  nlinarith [show (1:ℝ) ≤ K by exact_mod_cast kp]

def priceFactor (n : ℕ) : ℝ := 512+(2:ℝ)^n*n + (1+2^n*4)*204

theorem price_rate {B : ℕ} (n : ℕ) (bp : 0 < B) (kb : K ≤ B) (gp : 0 < G)
    (split : M=B^2*G) (cut : J=B^4) (tp : 0<τ) (tu : τ ≤ 1)
    (bl : 1/(B:ℝ) ≤ τ) (e : E ≤ 1/(B:ℝ)^8) (z : ζ ≤ 1/(B:ℝ)^8)
    (small : ε ≤ τ*(τ/64)^n) :
    price M K J G n τ E (512*ε) ζ ≤ priceFactor n * τ := by
  have h1 : 1 + (2:ℝ)^n*(4*K) ≤ (1+2^n*4)*B := by
    have hn : (1:ℝ) ≤ B := by exact_mod_cast bp
    have h2 : ((2:ℝ)^n*4)*K ≤ (2^n*4)*B := by gcongr
    linarith
  unfold price priceFactor
  rw [add_mul _ _ τ,add_mul _ _ τ]
  refine add_le_add (add_le_add (target_rate n tp tu small) (by exact le_of_eq (mul_assoc _ _ _).symm)) ?_
  apply (mul_le_mul_of_nonneg_left (drift_rate bp gp split cut e z)
    (by positivity : (0:ℝ) ≤ 1+2^n*(4*K))).trans
  apply (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
  rw [show (1+2^n*4:ℝ)*B * (204/(B:ℝ)^2) = (1+2^n*4)*204*(1/B) by field_simp]
  gcongr

def edgeFactor (k d : ℕ) :=
  (2:ℝ)^(k+d)*4*(d*(1+2*(k+d:ℝ))+d*1024) + (4:ℝ)^(2^d)*Many.endpoint k*4

theorem fees_rate (k d : ℕ) (rp : 0 < R) (hr : (H:ℝ)/R ≤ τ) :
    fees R H k d ((d:ℝ)*(1024*τ*R)) ≤ edgeFactor k d * τ := by
  rw [show fees R H k d ((d:ℝ)*(1024*τ*R)) =
    2^(k+d)*4*(d*(1+2*(k+d:ℝ))*(H/R)+d*1024*τ) +4^(2^d)*Many.endpoint k*4*(H/R) by
      unfold fees terminal Upper.ends; push_cast; field_simp]
  unfold edgeFactor
  rw [add_mul, mul_assoc ((2:ℝ)^(k+d)*4), add_mul]
  have he := Many.endpoint_nonneg k
  gcongr

end Niceness.Audit.Progression
