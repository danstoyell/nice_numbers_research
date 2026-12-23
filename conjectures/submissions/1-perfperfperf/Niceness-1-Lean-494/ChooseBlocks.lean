import SparsePrice
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Real

theorem sufficient_length {p : Params} {b ℓ : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ p.C₀)
    (hl : 4 * (p.C₀+1) * b ≤ ℓ * log (b:ℝ)) :
    (height p b + 1)^4 ≤ b^ℓ := by
  have hp : (0:ℝ) < b := by positivity
  have hc0 : 0 ≤ p.C₀ := by linarith
  have h1 : (2:ℝ) ≤ exp b := by
    have : (2:ℝ) ≤ b := by exact_mod_cast hb
    linarith [add_one_le_exp (b:ℝ)]
  have h2 : 1 ≤ exp (p.C₀*b) := one_le_exp (by positivity)
  have hu : (height p b:ℝ) + 1 ≤ exp ((p.C₀+1)*b) := by
    have h3 : (height p b:ℝ) ≤ exp (p.C₀*b) := Nat.floor_le (by positivity)
    rw [add_mul,one_mul,exp_add]
    nlinarith
  have h4 : ((height p b:ℝ)+1)^4 ≤ (b:ℝ)^ℓ := by
    apply (pow_le_pow_left₀ (by positivity) hu 4).trans
    rw [← exp_nat_mul,← exp_log (pow_pos hp ℓ),log_pow,exp_le_exp]
    push_cast
    linarith
  exact_mod_cast h4

theorem choose_blocks (C : ℝ) (hc : 1 ≤ C) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ∃ N : ℕ, ∀ b : ℕ, N ≤ b →
      ∃ J ℓ : ℕ, 0 < J ∧ 10*(J*ℓ) ≤ b ∧ (ℓ:ℝ) ≤ ξ*b ∧
        4 * (C+1) * b ≤ ℓ * log (b:ℝ) ∧
        (↑(b-1:ℕ):ℝ) * price b J ℓ τ ≤ τ^2/2 := by
  let A := 4*(C+1)
  let D := 20*(A+1)
  have hA : 0 < A := by unfold A; linarith
  have hD : 0 < D := by unfold D; positivity
  let τ := exp (-(5*D))
  have ht : 0 < τ := Real.exp_pos _
  have ht1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨τ,ht,ht1,?_⟩
  intro ξ hξ
  obtain ⟨N,hN⟩ := exists_nat_gt (max (exp (max D ((A+1)/ξ))) (24/τ^2))
  refine ⟨N+2,?_⟩
  intro b hb
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hp : (0:ℝ) < b := by linarith
  have hn := hN.le.trans (show (N:ℝ) ≤ b by exact_mod_cast (by omega : N ≤ b))
  have hsize : 24 ≤ τ^2*b := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < τ^2)).mp (le_of_max_le_right hn)
  let L := log (b:ℝ)
  have hbig : max D ((A+1)/ξ) ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) (le_of_max_le_left hn)
    rwa [Real.log_exp] at h
  have hDL := le_of_max_le_left hbig
  have hL : 0 < L := hD.trans_le hDL
  have hLb : L ≤ b := Real.log_le_self hp.le
  let J := ⌈L/D⌉₊
  let ℓ := ⌈A*b/L⌉₊
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hl : 0 < ℓ := Nat.ceil_pos.mpr (by positivity)
  have hj1 : L ≤ J * D := (div_le_iff₀ hD).mp (Nat.le_ceil _)
  have hl1 : A*b ≤ ℓ * L := (div_le_iff₀ hL).mp (Nat.le_ceil _)
  have hj2 : (J:ℝ) ≤ 2*L/D := by
    have h : (J:ℝ) < L/D+1 := Nat.ceil_lt_add_one (by positivity)
    have hu : 1 ≤ L/D := (one_le_div hD).mpr hDL
    rw [mul_div_assoc]
    linarith
  have hl2 : (ℓ:ℝ) ≤ (A+1)*b/L := by
    have h : (ℓ:ℝ) < A*b/L+1 := Nat.ceil_lt_add_one (by positivity)
    have hu : 1 ≤ (b:ℝ)/L := (one_le_div hL).mpr hLb
    rw [add_mul,one_mul,add_div]
    linarith
  have hfit : 10*(J*ℓ) ≤ b := by
    have hv : 10*((J:ℝ)*ℓ) ≤ b := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hj2 hl2 (Nat.cast_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 10))
      apply le_of_eq
      field_simp
      unfold D
      ring
    exact_mod_cast hv
  have hs : (ℓ:ℝ) ≤ ξ*b := by
    apply hl2.trans
    rw [div_le_iff₀ hL]
    have h := (div_le_iff₀ hξ).mp (le_of_max_le_right hbig)
    linarith [mul_le_mul_of_nonneg_right h hp.le]
  refine ⟨J,ℓ,hj,hfit,hs,hl1,?_⟩
  have htJ : τ^J * (b:ℝ)^5 ≤ 1 := by
    unfold τ
    rw [← exp_nat_mul,← exp_log (pow_pos hp 5),log_pow,← exp_add,Real.exp_le_one_iff]
    push_cast
    unfold L at hj1
    linarith
  have hsmall : J*ℓ ≤ b := by omega
  exact price_bound (by omega) (le_trans (Nat.le_mul_of_pos_right J hl) hsmall)
    (le_trans (Nat.le_mul_of_pos_left ℓ hj) hsmall) ht.le ht1 hsize htJ

end Niceness.Audit.Joint.Perm
