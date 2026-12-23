import BucketExact

/-! A short-bin collision is bounded by a positive kernel. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost.Mid

variable {P K D J x y : ℕ}

theorem bin_limits (hp : 0 < P) (x K D : ℕ) :
    let a := D*x^3/P/(K*D)
    (P:ℝ)*(index P K D x+K*D*(a:ℝ)) ≤ D*(x:ℝ)^3 ∧
    D*(x:ℝ)^3 ≤ P*(index P K D x+K*D*(a:ℝ)+1) := by
  intro a
  have h : index P K D x + K*D*a = D*x^3/P := Nat.mod_add_div _ _
  have l : P*(index P K D x+K*D*a) ≤ D*x^3 := by rw [h]; exact Nat.mul_div_le _ _
  have u : D*x^3 ≤ P*(index P K D x+K*D*a+1) := by
    rw [h,mul_comm P]
    exact ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

theorem close (hp : 0 < P) (hk : 0 < K) (hd : 0 < D) (he : index P K D x = index P K D y) :
    ∃ a : ℤ, (K:ℝ)*D*|(x:ℝ)^3/(P*K:ℝ)-(y:ℝ)^3/(P*K:ℝ)-a| ≤ 1 := by
  obtain ⟨xl,xu⟩ := bin_limits hp x K D
  obtain ⟨yl,yu⟩ := bin_limits hp y K D
  rw [he] at xl xu
  refine ⟨(↑(D*x^3/P/(K*D):ℕ):ℤ) - ↑(D*y^3/P/(K*D):ℕ),?_⟩
  rw [← abs_of_pos (show 0 < (K:ℝ)*D by positivity), ← abs_mul, abs_le]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  constructor <;> field_simp <;> linarith

theorem kernel_lower (hj : 0 < J) {t : ℝ} {a : ℤ}
    (h : 32*(J:ℝ)*|t-a| ≤ 1) :
    (J:ℝ) ≤ 4*fejAB J t := by
  have u := ray_moveAB J t 0 a
  have eq : ‖∑ q ∈ range J, turnZ (q*0)‖ = (J:ℝ) := by simp [turnZ]
  rw [eq,sub_zero] at u
  have hu : (J:ℝ) ≤ 2*‖∑ q ∈ range J, turnZ (q*t)‖ := by
    linarith [(abs_le.mp u).1,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg J)]
  have v := pow_le_pow_left₀ (Nat.cast_nonneg J) hu 2
  rw [fejAB, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith

theorem majorant (hp : 0 < P) (hk : 0 < K) (hj : 0 < J) (hd : K*D = 32*J)
    (he : index P K D x = index P K D y) :
    (J:ℝ) ≤ 4*fejAB J ((x:ℝ)^3/(P*K:ℝ)-(y:ℝ)^3/(P*K:ℝ)) := by
  obtain ⟨a,ha⟩ := close hp hk (Nat.pos_of_mul_pos_left (show 0 < K*D by rw [hd]; positivity)) he
  rw [← Nat.cast_mul,hd,Nat.cast_mul,Nat.cast_ofNat] at ha
  exact kernel_lower hj ha

end Niceness.Audit.Bucket
