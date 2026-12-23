import WeylHeight

/-!
# The two-frequency estimate (1) of Section 10

This bound has constant one, a saving exponent 1/1000 and no dependence on
the depth w. The assumptions allow arbitrary low residues and a high mask
of bounded variation. A weaker exponent will pay for the final sieve.
-/

namespace Niceness.Audit.Weyl
open Finset JointHeight
open Niceness.C3 (turnZ turn_add turn_norm turn_int)
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 230000

variable {K X α : ℝ} {b N B A₂ A₃ : ℕ} {k₂ k₃ : ℤ} {U Z : ℕ → ℂ}

theorem root_lower (hb : 400000000 ≤ b) (hx : Real.exp b ≤ X) :
    (b:ℝ) ≤ X^(1/10000:ℝ) := by
  have t : (400000000:ℝ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ ((b:ℝ)/20000)^2 := by nlinarith
    _ ≤ (Real.exp ((b:ℝ)/20000))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((b:ℝ)/20000)]) _
    _ = (Real.exp b)^(1/10000:ℝ) := by
      rw [sq,← Real.exp_add,← Real.exp_mul]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hx (by norm_num)

theorem scale (hb : 400000000 ≤ b) (hx : Real.exp b ≤ X) (hu : X ≤ (N:ℝ)^3) :
    let K := X^(1/1000:ℝ)
    100 ≤ K ∧ (b:ℝ) ≤ K ∧ K^600 ≤ X ∧ K^200 ≤ N := by
  have xp : 1 ≤ X := (Real.one_le_exp (Nat.cast_nonneg _)).trans hx
  have e := (root_lower hb hx).trans
    (Real.rpow_le_rpow_of_exponent_le xp (by norm_num : (1/10000:ℝ) ≤ 1/1000))
  have hk : 100 ≤ X^(1/1000:ℝ) := (show (100:ℝ) ≤ b by exact_mod_cast (by omega : 100 ≤ b)).trans e
  have h : (X^(1/1000:ℝ))^600 ≤ X := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ X)]
    exact (Real.rpow_le_rpow_of_exponent_le xp (by norm_num : (1/1000:ℝ)*(600:ℕ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  refine ⟨hk,e,h,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [← pow_mul]
  exact h.trans hu

theorem shift_window (hk : 100 ≤ K) (bk : (b:ℝ) ≤ K)
    (hn : K^200 ≤ N) (hb : 0 < B) (hbN : B^10 ≤ N) :
    ∃ M : ℕ, K^50 ≤ M ∧ (N:ℝ) ≤ 2*M*B^2*K^8 ∧ (B:ℝ)*M ≤ N ∧
      2*K*(2+(b:ℝ)^5*B)*B*M ≤ N := by
  have kp : 0 < K := by linarith
  have b1 : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have b4 : (B:ℝ)^4 ≤ N := by exact_mod_cast (Nat.pow_le_pow_right hb (by decide : 4≤10)).trans hbN
  have r : 2*(B:ℝ)^2*K^58 ≤ N := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := mul_le_mul b4 ((absorb hk (by norm_num : (4:ℝ) ≤ 100)
      (by decide : 116 < 200)).trans hn) (by positivity) (by positivity)
    linarith only [h]
  have t : 2*((B:ℝ)^2*K^8) ≤ N := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (grow hk (by decide : 8 ≤ 58)) (by positivity)).trans r
  obtain ⟨M,mp,mu,ml⟩ := window (by positivity) t
  refine ⟨M,?_,by linarith only [ml],?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(B:ℝ)^2*K^8 by positivity)
    linarith only [r,ml]
  · apply le_trans _ mu
    rw [mul_comm (M:ℝ)]
    apply mul_le_mul_of_nonneg_right _ mp.le
    exact (show (B:ℝ) ≤ (B:ℝ)^2 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [bigpower hk (by decide : 1 ≤ 8)]))
  apply le_trans _ mu
  rw [mul_comm (M:ℝ)]
  apply mul_le_mul_of_nonneg_right _ mp.le
  have z : 2+(b:ℝ)^5*B ≤ 3*K^5*B := by
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Nat.cast_nonneg (α:=ℝ) b) bk 5) (Nat.cast_nonneg (α:=ℝ) B)
    have v := le_mul_of_one_le_right (show 0 ≤ K^5 by positivity) b1
    linarith only [a,v,bigpower hk (by decide : 1 ≤ 5)]
  have c := mul_le_mul_of_nonneg_right (absorb hk (by norm_num : (6:ℝ) ≤ 100)
    (by decide : 6 < 8)) (sq_nonneg (B:ℝ))
  linarith only [c,mul_le_mul_of_nonneg_left z (show 0 ≤ 2*K*B by positivity)]

def correction (B A j : ℕ) (k : ℤ) (n : ℕ) : ℝ :=
  -(k * ((n^j%B:ℕ):ℝ) / (B*A))

theorem strip (hB : 0 < B) {A : ℕ} (hA : 0 < A) (j : ℕ) (k : ℤ) (n : ℕ) :
    turnZ (k*((n^j/B%A:ℕ):ℝ)/A) =
      turnZ (correction B A j k (n%B)) * turnZ (k*(n:ℝ)^j/(B*A)) := by
  have e := congrArg (fun i : ℕ => (i:ℝ)) (Nat.mod_add_div (n^j) B)
  have f := congrArg (fun i : ℕ => (i:ℝ)) (Nat.mod_add_div (n^j/B) A)
  push_cast at e f
  rw [← turn_add,← mul_one (turnZ (k*((n^j/B%A:ℕ):ℝ)/A)),← turn_int (k*(n^j/B/A:ℕ)),← turn_add]
  congr 1
  rw [correction,← Nat.pow_mod]
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp
  linear_combination (k:ℝ)*e + (k:ℝ)*B*f

theorem polynomial_average (hb : 400000000 ≤ b) (hB : 0 < B)
    (h₂ : 0 < A₂) (h₃ : 0 < A₃) (hbN : B^10 ≤ N)
    (hsize₂ : A₂*B^2 ≤ N^2) (hsize₃ : A₃*B^2 ≤ N^3)
    (hx : Real.exp b ≤ X) (hu : X ≤ (N:ℝ)^3)
    (hheight : ¬ HeightBelow A₂ k₂ X ∨ ¬ HeightBelow A₃ k₃ X)
    (hU : ∀ n, ‖U n‖ ≤ 1) (hZ : ∀ n, ‖Z n‖ ≤ 1)
    (hv : ∑ n ∈ range N, ‖Z (n+1)-Z n‖ ≤ (b:ℝ)^5*B) (α : ℝ) :
    ‖∑ n ∈ range N, U (n%B) * Z n * turnZ (phase B α A₂ A₃ k₂ k₃ n)‖ ≤
      (N:ℝ)/X^(1/1000:ℝ) := by
  let K := X^(1/1000:ℝ)
  obtain ⟨hk,bk,ex,hn⟩ := scale hb hx hu
  obtain ⟨M,hm,hlen,hl,hwin⟩ := shift_window hk bk hn hB hbN
  have kp : 0 < K := by change 100 ≤ K at hk; linarith
  rw [le_div_iff₀ kp]
  by_contra! h
  let f := fun n : ℕ => U (n%B) * turnZ (phase B α A₂ A₃ k₂ k₃ n)
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    simp only [f,norm_mul,turn_norm,mul_one]
    exact hU _
  have big : (N:ℝ) ≤ K * ‖∑ n ∈ range N, Z n*f n‖ := by
    unfold f
    rw [mul_comm K]
    convert h.le using 3
    exact sum_congr rfl (fun _ _ => by ring)
  have s := shift_large kp hf hZ hv hwin big
  refine no_large_shifts (α:=α) (w:=fun n => U (n%B)*Z n) ?_ hk ex hn
    (by exact_mod_cast hB) (by exact_mod_cast h₂) (by exact_mod_cast h₃) hm
    (by exact_mod_cast hsize₂) (by exact_mod_cast hsize₃) hlen hl hheight ?_
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hZ n)).trans (hU _)
  unfold f at s
  simp only [Nat.add_mul_mod_self_left,Nat.cast_add,Nat.cast_mul,← mul_sum,← mul_assoc] at s
  simpa only [mul_comm (Z _) (U _)] using s

private theorem reorder (u z a c d p q : ℂ) :
    u*z*(a*(c*p)*(d*q)) = u*c*d*z*(a*p*q) := by ring

theorem strip_pair (hB : 0 < B) (h₂ : 0 < A₂) (h₃ : 0 < A₃) (α : ℝ)
    (k₂ k₃ : ℤ) (u z : ℂ) (n : ℕ) :
    u*z*turnZ (α*n + k₂*((n^2/B%A₂:ℕ):ℝ)/A₂ + k₃*((n^3/B%A₃:ℕ):ℝ)/A₃) =
    u*turnZ (correction B A₂ 2 k₂ (n%B))*turnZ (correction B A₃ 3 k₃ (n%B))*z *
      turnZ (phase B α A₂ A₃ k₂ k₃ n) := by
  rw [turn_add,turn_add,strip hB h₂ 2 k₂ n,strip hB h₃ 3 k₃ n,phase,turn_add,turn_add]
  exact reorder _ _ _ _ _ _ _

/-- Equation (1) for both words, uniformly in the exterior, depth and twist. -/
theorem large_average (hb : 400000000 ≤ b) (hB : 0 < B)
    (h₂ : 0 < A₂) (h₃ : 0 < A₃) (hbN : B^10 ≤ N)
    (hsize₂ : A₂*B^2 ≤ N^2) (hsize₃ : A₃*B^2 ≤ N^3)
    (hx : Real.exp b ≤ X) (hu : X ≤ (N:ℝ)^3)
    (hheight : ¬ HeightBelow A₂ k₂ X ∨ ¬ HeightBelow A₃ k₃ X)
    (hU : ∀ n, ‖U n‖ ≤ 1) (hZ : ∀ n, ‖Z n‖ ≤ 1)
    (hv : ∑ n ∈ range N, ‖Z (n+1)-Z n‖ ≤ (b:ℝ)^5*B) (α : ℝ) :
    ‖∑ n ∈ range N, U (n%B) * Z n * turnZ (α*n +
      k₂*((n^2/B%A₂:ℕ):ℝ)/A₂ + k₃*((n^3/B%A₃:ℕ):ℝ)/A₃)‖ ≤
      (N:ℝ)/X^(1/1000:ℝ) := by
  let W := fun n => U n * turnZ (correction B A₂ 2 k₂ n) * turnZ (correction B A₃ 3 k₃ n)
  have hw : ∀ n, ‖W n‖ ≤ 1 := by
    intro n
    simpa only [W,norm_mul,turn_norm,mul_one] using hU n
  apply le_trans _ (polynomial_average hb hB h₂ h₃ hbN hsize₂ hsize₃ hx hu hheight hw hZ hv α)
  exact le_of_eq (congrArg (fun x : ℂ => ‖x‖)
    (sum_congr rfl (fun n _ => strip_pair hB h₂ h₃ α k₂ k₃ (U (n%B)) (Z n) n)))

end
end Niceness.Audit.Weyl

#print axioms Niceness.Audit.Weyl.large_average
