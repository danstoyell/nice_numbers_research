import SparseCut
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint Audit.Weyl

variable {b w m a : ℕ}

theorem digits_mod (b l x : ℕ) (f : Masks) :
    digitsAJ b l f (x%b^l) = digitsAJ b l f x := by
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have h : dig b (x%b^l) i = dig b x i := by
    unfold dig
    rw [show l = i+(l-i) by omega, pow_add,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega : l-i ≠ 0))]
  rw [h]

theorem cut_raw (b w m : ℕ) (f : Masks) (x : ℕ) :
    digitsAJ b (w+m+w) f x =
      outer b w m f x * digitsAJ b m (fun i => f (w+i)) (middle b w m x) := by
  rw [outer,middle,digits_mod,splitAL,splitAL]
  ring

theorem cut_project (Θ : Finset ℝ) (b w a m : ℕ) (f : Masks) (x : ℕ) :
    projectedAL Θ b (w+a) m f x = outer b w (a+m+a) f x *
      projectedAL Θ b a m (fun i => f (w+i)) (middle b w (a+m+a) x) := by
  have h₁ : (middle b w (a+m+a) x)/b^a%b^m = x/b^(w+a)%b^m := by
    rw [middle,show a+m+a = a+(m+a) by omega,pow_add b a,
      Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (pow_dvd_pow b (by omega : m ≤ m+a)),
      Nat.div_div_eq_div_mul,pow_add]
  have h₂ : digitsAJ b a (fun i => f (w+i)) (middle b w (a+m+a) x) =
      digitsAJ b a (fun i => f (w+i)) (x/b^w) := by
    rw [← digits_mod b a (middle _ _ _ _),middle,Nat.mod_mod_of_dvd _
      (pow_dvd_pow b (by omega : a ≤ a+m+a)),digits_mod]
  have h₃ : middle b w (a+m+a) x / b^(a+m) = x/b^(w+a+m)%b^a := by
    rw [middle,pow_add b (a+m),Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,
      ← pow_add,Nat.add_assoc]
  rw [projectedAL,projectedAL,outer,h₁,h₂,h₃,digits_mod,
    splitAL b w a,show w+a=a+w by omega]
  rw [splitAL b a w]
  rw [Nat.div_div_eq_div_mul,← pow_add]
  simp only [show a+w = w+a by omega, Nat.add_assoc]
  ring

end Niceness.SparseWork
