import WeylVariation
import WeylLarge

/-!
# Large frequencies in the sparse comparison, normalized on A b

All masks on the first and last w digits may be arbitrary one-bounded
functions. The congruence and the normalization by the number of roots
are included in the exponent here.
-/

namespace Niceness.Audit.Weyl
open Finset JointHeight Niceness.SparseWork
open Niceness.C3 (turnZ turn_add)
noncomputable section
set_option maxHeartbeats 400000

variable {b w m₂ m₃ k₂ k₃ : ℕ} {f₂ f₃ : ℕ → ℕ → ℂ} {X : ℝ}

theorem high_below {A k : ℕ} (ha : 0 < A) (h : high A k X) :
    ¬ HeightBelow A k X ∧ X < A := by
  rw [high_iff] at h
  refine ⟨?_,?_⟩
  · rintro ⟨d,p,hd,e⟩
    exact (h d hd p).not_ge e.le
  simpa [mul_comm] using h A ha k

theorem mask_sizes (hf : b ∈ powTwoFamily) (hb : 512 ≤ b)
    (hl : ∀ n ∈ A b, len b (n^2) = w+m₂+w ∧ len b (n^3) = w+m₃+w) :
    rootLen b*2 ≤ w+m₂+w+2 ∧ rootLen b*3 ≤ w+m₃+w+2 ∧
      b^m₂*(b^w)^2 ≤ (b^rootLen b)^2 ∧ b^m₃*(b^w)^2 ≤ (b^rootLen b)^3 := by
  have bp : 0 < b := by omega
  obtain ⟨n,hn⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) (Low.full_sieve hf hb))
  have u := hl n hn
  have v := Joint.legal_bands hf hn
  dsimp only at v
  refine ⟨by omega,by omega,?_,?_⟩ <;>
    rw [← pow_mul,← pow_mul,← pow_add] <;> exact Nat.pow_le_pow_right bp (by omega)

theorem normalization (hf : b ∈ powTwoFamily) (hb : 400000000 ≤ b)
    (hx : Real.exp b ≤ X) :
    (b:ℝ)*(((b^rootLen b:ℕ):ℝ)/X^(1/1000:ℝ)) ≤
      ((A b).card:ℝ)/X^(1/10000:ℝ) := by
  have h := Low.full_sieve hf (by omega)
  have xp : 0 < X := (Real.exp_pos _).trans_le hx
  have b2 : ((b^rootLen b:ℕ):ℝ) ≤ (b:ℝ)^2*(A b).card := by
    have h2 : b^rootLen b ≤ b^2*(A b).card := by
      apply le_trans _ (Nat.mul_le_mul_left _ h)
      rw [← pow_add,Nat.add_sub_of_le (by unfold rootLen; omega)]
    exact_mod_cast h2
  have l := root_lower hb hx
  have y : 1 ≤ X^(1/10000:ℝ) := by
    exact (show (1:ℝ) ≤ b by exact_mod_cast (by omega : 1 ≤ b)).trans l
  have t : (b:ℝ)^3*X^(1/10000:ℝ) ≤ X^(1/1000:ℝ) := by
    calc
      _ ≤ (X^(1/10000:ℝ))^3*X^(1/10000:ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) l _) (by positivity)
      _ ≤ (X^(1/10000:ℝ))^10 := by rw [← pow_succ]; exact pow_le_pow_right₀ y (by decide)
      _ = _ := by rw [← Real.rpow_mul_natCast xp.le]; norm_num
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) (A b).card),
    mul_le_mul_of_nonneg_right b2 (show 0 ≤ (b:ℝ)*X^(1/10000:ℝ) by positivity)]

theorem twist_identity (bp : 0 < b) (w m₂ m₃ k₂ k₃ : ℕ) (f₂ f₃ : ℕ → ℕ → ℂ)
    (α : ℝ) (n : ℕ) :
    outer b w m₂ f₂ (n^2) * outer b w m₃ f₃ (n^3) *
      turnZ ((k₂:ℝ)/(b^m₂:ℕ)*middle b w m₂ (n^2)) *
      turnZ ((k₃:ℝ)/(b^m₃:ℕ)*middle b w m₃ (n^3)) * interval b n * turnZ (α*n) =
    lowMask b w f₂ f₃ (n%b^w) * highMask b w m₂ m₃ f₂ f₃ n *
      turnZ (α*n + ((k₂:ℤ):ℝ)*((n^2/b^w%b^m₂:ℕ):ℝ)/(b^m₂:ℕ) +
        ((k₃:ℤ):ℝ)*((n^3/b^w%b^m₃:ℕ):ℝ)/(b^m₃:ℕ)) := by
  rw [outer_split bp,turn_add,turn_add,Int.cast_natCast,Int.cast_natCast]
  unfold middle
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  ring

/-- The estimate needed at any shell boundary X. Only one of the two
frequencies needs to be above X. -/
theorem masked_average (hf : b ∈ powTwoFamily) (hb : 400000000 ≤ b)
    (hw : 10*w ≤ rootLen b)
    (hl : ∀ n ∈ A b, len b (n^2) = w+m₂+w ∧ len b (n^3) = w+m₃+w)
    (hx : Real.exp b ≤ X) (h : high (b^m₂) k₂ X ∨ high (b^m₃) k₃ X)
    (h₂ : ∀ i, ∀ d < b, ‖f₂ i d‖ ≤ 1) (h₃ : ∀ i, ∀ d < b, ‖f₃ i d‖ ≤ 1) :
    ‖∑ n ∈ A b, outer b w m₂ f₂ (n^2) * outer b w m₃ f₃ (n^3) *
      turnZ ((k₂:ℝ)/(b^m₂:ℕ)*middle b w m₂ (n^2)) *
      turnZ ((k₃:ℝ)/(b^m₃:ℕ)*middle b w m₃ (n^3))‖ ≤
        ((A b).card:ℝ)/X^(1/10000:ℝ) := by
  have bp : 0 < b := by omega
  let N := b^rootLen b
  have np : 0 < N := by unfold N; positivity
  have bN : (b^w)^10 ≤ N := by
    rw [← pow_mul,Nat.mul_comm]; exact Nat.pow_le_pow_right bp hw
  obtain ⟨l₂,l₃,s₂,s₃⟩ := mask_sizes hf (by omega) hl
  have t : (¬ HeightBelow (b^m₂:ℕ) k₂ X ∨ ¬ HeightBelow (b^m₃:ℕ) k₃ X) ∧
      X ≤ (N:ℝ)^3 := by
    rcases h with h|h
    · obtain ⟨e,a⟩ := high_below (by positivity) h
      refine ⟨.inl e,a.le.trans ?_⟩
      exact_mod_cast ((Nat.le_mul_of_pos_right _ (by positivity)).trans s₂).trans
        (Nat.pow_le_pow_right np (by decide : 2≤3))
    obtain ⟨e,a⟩ := high_below (by positivity) h
    refine ⟨.inr e,a.le.trans ?_⟩
    exact_mod_cast (Nat.le_mul_of_pos_right _ (by positivity)).trans s₃
  apply le_trans _ (normalization hf hb hx)
  apply sieve_bound (by omega)
  intro α
  have u := large_average hb (by positivity) (by positivity) (by positivity)
    bN s₂ s₃ hx t.2 t.1 (low_cap (w:=w) bp h₂ h₃) (high_cap bp h₂ h₃)
    (high_variation (by omega) h₂ h₃ l₂ l₃) α
  simpa only [twist_identity bp] using u

end
end Niceness.Audit.Weyl

#print axioms Niceness.Audit.Weyl.masked_average
