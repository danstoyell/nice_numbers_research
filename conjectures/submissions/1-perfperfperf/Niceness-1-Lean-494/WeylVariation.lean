import WeylSieve

/-!
# Periodic low masks and variation of the two high masks

For the latter we use the sum of the two leading quotients together
with a truncated total length. Each is monotone on the full interval.
A change in the high factor forces this sum to increase by at least one.
-/

namespace Niceness.Audit.Weyl
open Finset Niceness.SparseWork
noncomputable section

variable {b w m₂ m₃ : ℕ} {f₂ f₃ : ℕ → ℕ → ℂ}

def lowMask (b w : ℕ) (f₂ f₃ : ℕ → ℕ → ℂ) (n : ℕ) :=
  digitsAJ b w f₂ (n^2) * digitsAJ b w f₃ (n^3)

def headIndex (b w m j n : ℕ) := n^j/b^(w+m)

def highMask (b w m₂ m₃ : ℕ) (f₂ f₃ : ℕ → ℕ → ℂ) (n : ℕ) :=
  digitsAJ b w (fun i => f₂ (w+m₂+i)) (headIndex b w m₂ 2 n) *
  digitsAJ b w (fun i => f₃ (w+m₃+i)) (headIndex b w m₃ 3 n) * interval b n

theorem digits_cap {f : ℕ → ℕ → ℂ} (hb : 0 < b) (hf : ∀ i, ∀ d < b, ‖f i d‖ ≤ 1)
    (w n : ℕ) : ‖digitsAJ b w f n‖ ≤ 1 := by
  rw [digitsAJ,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _ (Nat.mod_lt _ hb))

theorem low_cap (hb : 0 < b) (h₂ : ∀ i, ∀ d < b, ‖f₂ i d‖ ≤ 1)
    (h₃ : ∀ i, ∀ d < b, ‖f₃ i d‖ ≤ 1) (n : ℕ) : ‖lowMask b w f₂ f₃ n‖ ≤ 1 := by
  rw [lowMask,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (digits_cap hb h₃ _ _)).trans (digits_cap hb h₂ _ _)

theorem high_cap (hb : 0 < b) (h₂ : ∀ i, ∀ d < b, ‖f₂ i d‖ ≤ 1)
    (h₃ : ∀ i, ∀ d < b, ‖f₃ i d‖ ≤ 1) (n : ℕ) : ‖highMask b w m₂ m₃ f₂ f₃ n‖ ≤ 1 := by
  rw [highMask,norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (by unfold interval; split <;> simp)).trans
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (digits_cap hb (fun i => h₃ (w+m₃+i)) _ _)).trans
  exact digits_cap hb (fun i => h₂ (w+m₂+i)) _ _

theorem low_power (hb : 0 < b) (f : ℕ → ℕ → ℂ) (w j n : ℕ) :
    digitsAJ b w f ((n%b^w)^j) = digitsAJ b w f (n^j) := by
  have e (y : ℕ) : digitsAJ b w f (y%b^w) = digitsAJ b w f y := by
    unfold digitsAJ
    apply prod_congr rfl
    intro i hi
    apply congrArg (f i)
    conv => rhs; rw [← Nat.mod_add_div y (b^w)]
    exact (C3.digit_shift hb (mem_range.mp hi) _ _).symm
  rw [← e ((n%b^w)^j),← Nat.pow_mod,e]

theorem outer_split (hb : 0 < b) (n : ℕ) :
    lowMask b w f₂ f₃ (n%b^w) * highMask b w m₂ m₃ f₂ f₃ n =
      outer b w m₂ f₂ (n^2) * outer b w m₃ f₃ (n^3) * interval b n := by
  unfold lowMask highMask headIndex outer
  rw [low_power hb,low_power hb]
  ring

def bandLevel (b n : ℕ) := min (b+1) (len b (n^2)+len b (n^3))

def cutIndex (b w m₂ m₃ n : ℕ) :=
  bandLevel b n + headIndex b w m₂ 2 n + headIndex b w m₃ 3 n

theorem band_mono (hb : 2 ≤ b) : Monotone (bandLevel b) := by
  have mono : Monotone (len b) := by
    intro i j hij
    by_cases e : i=0
    · simp [e,len]
    rw [len_eq_log hb e,len_eq_log hb (by omega)]
    exact Nat.succ_le_succ (Nat.log_mono_right hij)
  intro i j hij
  exact min_le_min le_rfl (Nat.add_le_add (mono (Nat.pow_le_pow_left hij 2))
    (mono (Nat.pow_le_pow_left hij 3)))

theorem high_increment (hb : 2 ≤ b) (h₂ : ∀ i, ∀ d < b, ‖f₂ i d‖ ≤ 1)
    (h₃ : ∀ i, ∀ d < b, ‖f₃ i d‖ ≤ 1) (n : ℕ) :
    ‖highMask b w m₂ m₃ f₂ f₃ (n+1) - highMask b w m₂ m₃ f₂ f₃ n‖ ≤
      2*(cutIndex b w m₂ m₃ (n+1):ℝ)-2*cutIndex b w m₂ m₃ n := by
  have h : bandLevel b n ≤ bandLevel b (n+1) := band_mono hb (by omega)
  have u (m j : ℕ) : headIndex b w m j n ≤ headIndex b w m j (n+1) :=
    Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ n) _)
  by_cases e : cutIndex b w m₂ m₃ n < cutIndex b w m₂ m₃ (n+1)
  · have e' : (cutIndex b w m₂ m₃ n:ℝ)+1 ≤ cutIndex b w m₂ m₃ (n+1) := by
      exact_mod_cast Nat.succ_le_of_lt e
    apply (norm_sub_le _ _).trans
    have t := high_cap (w:=w) (m₂:=m₂) (m₃:=m₃) (show 0 < b by omega) h₂ h₃
    linarith only [t n,t (n+1),e']
  have a := u m₂ 2
  have c := u m₃ 3
  unfold cutIndex at e ⊢
  have p : bandLevel b (n+1) = bandLevel b n := by omega
  have q : headIndex b w m₂ 2 (n+1) = headIndex b w m₂ 2 n := by omega
  have r : headIndex b w m₃ 3 (n+1) = headIndex b w m₃ 3 n := by omega
  have z : interval b (n+1) = interval b n := by
    unfold bandLevel at p
    unfold interval
    split_ifs <;> first | rfl | omega
  simp only [highMask,q,r,p,z,sub_self,norm_zero,le_refl]

theorem head_cap {j m : ℕ} (hb : 0 < b) (h : rootLen b*j ≤ w+m+w+2) :
    headIndex b w m j (b^rootLen b) ≤ b^2*b^w := by
  unfold headIndex
  have he : (b^rootLen b)^j ≤ b^2*b^w*b^(w+m) := by
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hb (by omega)
  exact (Nat.div_le_div_right he).trans_eq (Nat.mul_div_cancel _ (by positivity))

theorem high_variation (hb : 512 ≤ b) (h₂ : ∀ i, ∀ d < b, ‖f₂ i d‖ ≤ 1)
    (h₃ : ∀ i, ∀ d < b, ‖f₃ i d‖ ≤ 1)
    (l₂ : rootLen b*2 ≤ w+m₂+w+2) (l₃ : rootLen b*3 ≤ w+m₃+w+2) :
    ∑ n ∈ range (b^rootLen b), ‖highMask b w m₂ m₃ f₂ f₃ (n+1) - highMask b w m₂ m₃ f₂ f₃ n‖ ≤
      (b:ℝ)^5 * ((b^w:ℕ):ℝ) := by
  let N := b^rootLen b
  apply (sum_le_sum (s:=range N) (fun n _ => high_increment (w:=w) (m₂:=m₂) (m₃:=m₃)
    (by omega : 2 ≤ b) h₂ h₃ n)).trans
  rw [sum_range_sub (fun n => 2*(cutIndex b w m₂ m₃ n:ℝ))]
  apply (sub_le_self _ (by positivity)).trans
  have bp : 0 < b := by omega
  have c : cutIndex b w m₂ m₃ N ≤ 3*b^2*b^w := by
    have h : bandLevel b N ≤ b^2*b^w :=
      (min_le_left _ _).trans ((show b+1 ≤ b^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    unfold cutIndex
    have e : headIndex b w m₂ 2 N ≤ b^2*b^w := head_cap bp l₂
    have f : headIndex b w m₃ 3 N ≤ b^2*b^w := head_cap bp l₃
    linarith
  have z : 2*cutIndex b w m₂ m₃ N ≤ b^5*b^w := by
    apply (Nat.mul_le_mul_left 2 c).trans
    have a : 6 ≤ b^3 := (show 6 ≤ b by omega).trans (Nat.le_self_pow (by decide) _)
    linarith only [Nat.mul_le_mul_right (b^2*b^w) a]
  exact_mod_cast z

end
end Niceness.Audit.Weyl
