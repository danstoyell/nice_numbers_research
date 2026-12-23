import UpperSlopeScale

/-!
# Actual target and nuisance slopes in Section 6

Use affine nuisances for every square or any copy involving only the
other lift. A cubic nuisance involving the same lift uses the precise
slope of its block. Only for the blocks below P² can the offset differ.
-/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

def cube (P Q : ℕ) (x : ℝ) (i : ℕ) : ℝ := 3*(x+P*i)^2/Q

def test (α β : ℕ → ℝ) (a s : ℤ) (i : ℕ) : ℝ := a*α i + s*β i

def Allowed (K W : ℕ) (α β : ℝ) (a s : ℤ) : Prop :=
  (∃ d : ℕ, K ∣ d ∧ β = d*α ∧ a+s*d=0) ∨
  (∃ d : ℕ, W ≤ d ∧ α = d*β ∧ a*d+s=0)

inductive Nuisance (P Q K W : ℕ) (x : ℝ) : (ℕ → ℝ) → Prop
  | affine (l r : ℝ) : Nuisance P Q K W x (fun i => l*i+r)
  | cubic (D : ℕ) (y : ℝ) (dp : 0 < D)
      (pd : P^2 ∣ D ∨ D ∣ P^2) (offset : y=x ∨ D ≤ P^2)
      (disjoint : (D ∣ Q ∧ D*K ∣ Q) ∨ (Q ∣ D ∧ Q*W ≤ D)) :
      Nuisance P Q K W x (cube P D y)

def Fail (X : ℝ) (K W : ℕ) (α β : ℝ) (a s : ℤ) :=
  NearInteger (a*α+s*β) (2/X^300) ∧ ¬ Allowed K W α β a s

variable {X x y : ℝ} {P Q D T K W : ℕ} {a s : ℤ} {β : ℕ → ℝ}

theorem affine_test (w : Window X P Q T) (ap : a ≠ 0) (ha : |(a:ℝ)| ≤ X^10)
    (s : ℤ) (l r : ℝ) :
    ((Bad X T (test (cube P Q x) (fun i => l*i+r) a s)).card:ℝ) ≤ T/X^22 := by
  have qp := w.qp
  have nz : (a:ℝ)/Q+(0:ℤ)/((1:ℕ):ℝ) ≠ 0 := by
    simp only [Int.cast_zero,zero_div,add_zero]
    exact div_ne_zero (by exact_mod_cast ap) (by positivity)
  apply sparse (a:=3*(P:ℝ)^2*((a:ℝ)/Q+(0:ℤ)/((1:ℕ):ℝ)))
    (c:=6*a*x*P/Q+s*l) (d:=3*a*x^2/Q+s*r) w.large w.length
  · intro n
    unfold test cube quadratic
    push_cast
    ring
  exact obstruction w (by decide : 0 < (1:ℕ)) (.inr (one_dvd _)) (.inr (one_dvd _))
    ap ha (by rw [Int.cast_zero,abs_zero]; exact pow_nonneg w.xp.le _) nz

theorem cubic_test (w : Window X P Q T) (dp : 0 < D)
    (pd : P^2 ∣ D ∨ D ∣ P^2) (qd : Q ∣ D ∨ D ∣ Q)
    (ap : a ≠ 0) (ha : |(a:ℝ)| ≤ X^10) (hs : |(s:ℝ)| ≤ X^10)
    (ne : (a:ℝ)/Q+s/D ≠ 0) :
    ((Bad X T (test (cube P Q x) (cube P D y) a s)).card:ℝ) ≤ T/X^22 := by
  apply sparse (a:=3*(P:ℝ)^2*((a:ℝ)/Q+s/D))
    (c:=6*a*x*P/Q+6*s*y*P/D) (d:=3*a*x^2/Q+3*s*y^2/D) w.large w.length
  · intro n; unfold test cube quadratic; ring
  exact obstruction w dp pd qd ap ha hs ne

theorem exceptional (w : Window X P Q T) (dp : 0 < D)
    (offset : y=x ∨ D ≤ P^2)
    (disjoint : (D ∣ Q ∧ D*K ∣ Q) ∨ (Q ∣ D ∧ Q*W ≤ D))
    (ap : a ≠ 0) (ha : |(a:ℝ)| ≤ X^10)
    (eq : (a:ℝ)/Q+s/D = 0) (i : ℕ) :
    Allowed K W (cube P Q x i) (cube P D y i) a s := by
  have qp := w.qp
  have xp := w.xp
  have pp := w.pp
  have e : (a:ℝ)*D + s*Q = 0 := by field_simp at eq; linarith only [eq]
  have ad : (a:ℝ) ≠ 0 := by exact_mod_cast ap
  have sp : s ≠ 0 := by
    rintro rfl
    simp [ad,dp.ne'] at e
  have ul : (Q:ℝ) ≤ X^10 * D := by
    have t := congrArg abs (eq_neg_of_add_eq_zero_left e)
    rw [abs_neg,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at t
    have up := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) D)
    have low := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) Q)
      (integer_bound (z:=s) (by exact_mod_cast sp))
    linarith only [up,t,low]
  rcases offset with rfl|small
  · rcases disjoint with ⟨⟨u,hu⟩,h⟩|⟨⟨u,hu⟩,h⟩
    · have h' : K ∣ u := (Nat.mul_dvd_mul_iff_left dp).mp (by rw [← hu]; exact h)
      have he : (a:ℝ)+s*u=0 := by
        apply mul_left_cancel₀ (show (D:ℝ) ≠ 0 by positivity)
        rw [hu,Nat.cast_mul] at e
        linarith only [e]
      refine .inl ⟨u,h',?_,by exact_mod_cast he⟩
      have up := Nat.pos_of_mul_pos_left (hu ▸ qp : 0 < D*u)
      rw [hu,cube,cube,Nat.cast_mul];field_simp
    have h' := Nat.le_of_mul_le_mul_left (h.trans_eq hu) qp
    have he : (a:ℝ)*u+s=0 := by
      apply mul_left_cancel₀ (show (Q:ℝ) ≠ 0 by positivity)
      rw [hu,Nat.cast_mul] at e
      linarith only [e]
    refine .inr ⟨u,h',?_,by exact_mod_cast he⟩
    have up := Nat.pos_of_mul_pos_left (hu ▸ dp : 0 < Q*u)
    rw [hu,cube,cube,Nat.cast_mul];field_simp
  exfalso
  have small' : (D:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast small
  have v : (T:ℝ)^2 ≤ X^12 := by
    apply le_of_mul_le_mul_left _ (show 0 < (P:ℝ)^2 by positivity)
    linarith only [w.lower,mul_le_mul_of_nonneg_left
      (ul.trans (mul_le_mul_of_nonneg_left small' (pow_pos xp 10).le)) (sq_nonneg X)]
  have u := le_self_pow₀ (show 1 ≤ (T:ℝ) by
    linarith only [w.length,bigpower w.base (by decide : 1 ≤ 500)]) (by decide : (2:ℕ) ≠ 0)
  linarith only [u,v,w.length,bigpower w.base (by decide : 1 ≤ 12),
    absorb w.base (by norm_num : (2:ℝ) ≤ 100) (by decide : 12 < 500)]

theorem test_bound (w : Window X P Q T) (hβ : Nuisance P Q K W x β)
    (ap : a ≠ 0) (ha : |(a:ℝ)| ≤ X^10) (hs : |(s:ℝ)| ≤ X^10) :
    (((range T).filter fun i => Fail X K W (cube P Q x i) (β i) a s).card:ℝ) ≤ T/X^22 := by
  cases hβ with
  | affine l r =>
    apply le_trans _ (affine_test (x:=x) w ap ha s l r)
    apply Nat.cast_le.mpr
    exact card_le_card (fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
  | cubic D y dp pd offset disjoint =>
    by_cases e : (a:ℝ)/Q+s/D = 0
    · have empty : ((range T).filter fun i =>
          Fail X K W (cube P Q x i) (cube P D y i) a s) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        exact (mem_filter.mp hi).2.2 (exceptional w dp offset disjoint ap ha e i)
      rw [empty,card_empty,Nat.cast_zero]
      positivity
    have qd := disjoint.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
    apply le_trans _ (cubic_test (x:=x) (y:=y) w dp pd qd ap ha hs e)
    apply Nat.cast_le.mpr
    exact card_le_card (fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)

end
end Niceness.Audit.UpperSlope
