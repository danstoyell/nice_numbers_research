import BucketFreeze

/-! Two preliminary differences. The central product is arbitrary. -/
noncomputable section
namespace Niceness.Audit.Paired
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {Y K Q N P R S : ℕ}

def signal (Y : ℕ) (Z : ℕ → ℂ) (ξ : ℝ) (G : ℤ → ℂ) (n : ℕ) :=
  Z (n/Y)*turnZ (ξ*n)*G n

def along (P Y h : ℕ) (G : ℤ → ℂ) (k y z : ℕ) :=
  let n : ℤ := ((Y*k+y:ℕ):ℤ)+P*z
  G n * conj (G (n+h))

def corr (N h : ℕ) (f : ℕ → ℂ) := ∑ n ∈ range N, f n * conj (f (n+h))
def line (P R h v x : ℕ) (G : ℤ → ℂ) :=
  ‖∑ z ∈ range R, fourAB G ((x:ℤ)+P*z) h v‖

theorem centered (hy : 0 < Y) (Z : ℕ → ℂ) (ξ : ℝ) (G : ℤ → ℂ)
    {h : ℕ} (hh : Y ∣ h) (k y z : ℕ) (hY : y < Y) :
    signal Y Z ξ G (locAB Y K k y z)*conj (signal Y Z ξ G (locAB Y K k y z+h)) =
    factorAB Y K Z ξ (fun _ => h) k z * along (Y*K) Y h G k y z := by
  have v : (locAB Y K k y z+h)/Y=K*z+k+h/Y := by
    conv_lhs => rw [← Nat.mul_div_cancel' hh,Nat.add_mul_div_left _ _ hy,loc_divAB hy K k y z hY]
  have e (n : ℕ) : turnZ (ξ*n)*conj (turnZ (ξ*((n+h:ℕ):ℝ))) = turnZ (-(ξ*h)) := by
    rw [← turn_neg,← turn_add,Nat.cast_add];congr 1;ring
  unfold signal factorAB along
  rw [v,loc_divAB hy K k y z hY,← e (locAB Y K k y z),map_mul,map_mul]
  have a : ((locAB Y K k y z):ℤ) = ((Y*k+y:ℕ):ℤ)+((Y*K:ℕ):ℤ)*z := by
    rw [locAB,Nat.cast_add,Nat.cast_mul (Y*K),add_comm]
  rw [Nat.cast_add (locAB Y K k y z) h (R:=ℤ),a]
  ring

theorem cut (Y R : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ z ∈ range R, ‖∑ y ∈ range Y, f y z‖^2 ≤
      2*∑ v ∈ range Y, ∑ y ∈ range Y, ‖∑ z ∈ range R, f y z*conj (f (y+v) z)‖ := by
  refine (sum_le_sum (fun z _ => triangleY Y (fun y => f y z))).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro v _
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le Y v))
    (fun _ _ _ => norm_nonneg _))
  apply sum_le_sum
  intro y _
  rw [← Complex.re_sum]
  exact Complex.re_le_norm _

theorem along_bound (P K R Y h : ℕ) (base : P=Y*K) (G : ℤ → ℂ) :
    ∑ k ∈ range K, ∑ z ∈ range R, ‖∑ y ∈ range Y, along P Y h G k y z‖^2 ≤
      2*∑ v ∈ range Y, ∑ x ∈ range P, line P R h v x G := by
  refine (sum_le_sum (fun k _ => cut Y R (along P Y h G k))).trans_eq ?_
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [base,real_blocks]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro y _
  unfold line
  congr 1
  apply sum_congr rfl
  intro z _
  simp only [along,fourAB,Nat.cast_add,Nat.cast_mul]
  rw [show (Y:ℤ)*k+(y+v)+Y*K*z=Y*k+y+Y*K*z+v by ring]

end Niceness.Audit.Paired
