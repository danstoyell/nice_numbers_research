import ProgressionGrid
import ProgressionStep

/-! # Every selected dilate is aligned with the target grid -/
noncomputable section
namespace Niceness.Audit.Progression
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {K L W H : ℕ} {α β τ : ℝ} {u : ℕ × ℕ} {upper : Bool} {t : ℤ}

def shift (K L : ℕ) (upper : Bool) (t : ℤ) (u : ℕ × ℕ) := (code K L upper u : ℤ)*t

theorem code_angle (kp : 0 < K) (lp : 0 < L) (tp : 0 < τ)
    (hu : u ∈ grid K L τ) (upper : Bool) :
    edgeAD (τ/(64*K)) (code K L upper u * angle K L upper - u.1/K) := by
  cases upper
  · refine ⟨u.2,?_⟩
    simp only [code,angle,Bool.false_eq_true,↓reduceIte]
    push_cast
    rw [show ((u.1:ℝ)+K*u.2)*(1/K)-u.1/K-u.2=0 by field_simp;ring,abs_zero]
    positivity
  · refine ⟨0,?_⟩
    simp only [code,angle,↓reduceIte,Int.cast_zero,sub_zero]
    push_cast
    rw [show ((u.2:ℝ)+L*u.1)*(1/(K*L))-u.1/K=u.2/(K*L) by field_simp;ring,
      abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right (side_bound tp (mem_product.mp hu).2)
      (Nat.cast_nonneg (α:=ℝ) K)]

theorem Step.aligned (h : Step K L W H α β upper t) (kp : 0 < K) (lp : 0 < L)
    (tp : 0 < τ) (hu : u ∈ grid K L τ) :
    alignedAF K (τ/(16*K)) α (shift K L upper t u) u.1 := by
  have hn := code_bound tp kp lp hu upper
  let n := code K L upper u
  have hn' : (n:ℝ) * (1/((K:ℝ)*(K*L))) ≤ τ/(32*K) := by
    rw [← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) K)]
  obtain ⟨p,hp⟩ := h.target
  obtain ⟨q,hq⟩ := code_angle kp lp tp hu upper
  have a : |(n:ℝ)*(t*α-angle K L upper-p)| ≤ τ/(32*K) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hn'
  refine ⟨(n:ℤ)*p+q,?_⟩
  change |(((n:ℤ)*t:ℤ):ℝ)*α-((u.1:ℤ):ℝ)/K-(((n:ℤ)*p+q:ℤ):ℝ)| ≤ _
  push_cast
  rw [show (n:ℝ)*t*α-u.1/K-(n*p+q) =
    n*(t*α-angle K L upper-p)+(n*angle K L upper-u.1/K-q) by ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add a hq).trans (by
    field_simp
    linarith)

theorem Step.frozen (h : Step K L W H α β upper t) (kp : 0 < K) (wp : 0 < W)
    (lp : 0 < L) (tp : 0 < τ) (hu : u ∈ grid K L τ) :
    edgeAD (τ/W) (shift K L upper t u*β) := by
  have hn := code_bound tp kp lp hu upper
  let n := code K L upper u
  obtain ⟨p,hp⟩ := h.freeze
  refine ⟨(n:ℤ)*p,?_⟩
  change |(((n:ℤ)*t:ℤ):ℝ)*β-(((n:ℤ)*p:ℤ):ℝ)| ≤ _
  push_cast
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)).trans
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) W)
  linarith [show 0 ≤ (n:ℝ)*W by positivity]

end Niceness.Audit.Progression
