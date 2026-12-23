import MixBoth
import PermScale
/-!
# Mixing for exponential denominator cutoffs
This proves the whole permutation estimate needed by the reduction for #1.
The order of choice is any fixed C ≥ 1, then a sufficiently small fixed η.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Real Finset Perm

theorem permutation_l1 (C : ℝ) (hc : 1 ≤ C) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/20 ∧ ∃ B : ℕ,
      ∀ p : Params, p.C₀ = C → 0 ≤ p.η → p.η ≤ η₀ →
      ∀ b ∈ powTwoFamily, B ≤ b → ∀ n ∈ A b, ∀ t : Target b, 0 < assignments p b n t →
        (∑ r ∈ offDiagonal p b, ‖fourierSum p b n t r‖) ≤ Fintype.card (Orders p b n t) := by
  obtain ⟨τ,ht,ht1,hbl⟩ := choose_blocks C hc
  obtain ⟨δ,κ,m,hd,hd1,ht',hm,hκ,hcκ,hmκ⟩ := aux_choice ht ht1
  obtain ⟨ξ,hξ,N,hN⟩ := dense_scale κ hκ
  obtain ⟨R,hR⟩ := hbl (min ξ κ) (by positivity)
  obtain ⟨T,hT⟩ := exists_nat_gt (max (4/κ) (1/δ^2))
  have h20 : κ/12 ≤ 1/20 := by linarith
  refine ⟨κ/12,by positivity,h20,N+R+T+2,?_⟩
  intro p hC h0 hη b hf hb n hn t hz
  subst C
  have he : Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact even_two.pow_of_ne_zero (by omega)
  have hu := hT.le.trans (show (T:ℝ) ≤ b by exact_mod_cast (by omega : T ≤ b))
  have hlarge : 1 ≤ δ^2*b := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < δ^2)).mp (le_of_max_le_right hu)
  have hkb : 4 ≤ κ*b := by
    rw [mul_comm]; exact (div_le_iff₀ hκ).mp (le_of_max_le_left hu)
  let K := ⌈κ*b⌉₊
  have hk : (K:ℝ) ≤ κ*b+1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨J,ℓ,hJ,hfit,hl,hlen,hprice⟩ := hR b (by omega)
  have hlκ := hl.trans (mul_le_mul_of_nonneg_right (min_le_right ξ κ) (Nat.cast_nonneg b))
  have hlξ := hl.trans (mul_le_mul_of_nonneg_right (min_le_left ξ κ) (Nat.cast_nonneg b))
  have hscale := hN b ℓ K (by omega) hlξ (Nat.le_ceil _)
  have hx := exterior_small h0 hη hκ hf hn
  obtain ⟨hs,hs',h2,h3⟩ := mix_room hf hn hx hcκ hmκ hkb hlκ hk
  exact two_ranges hf (by omega) he hc hn (has_room h0 (hη.trans h20) hf hn) hz hJ hfit
    hlen hprice ht ht1 ht' hd hd1 hlarge hm hs hs' h2 h3 hscale

theorem mixing_exponential (C : ℝ) (hc : 1 ≤ C) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/20 ∧
      ∀ p : Params, p.C₀ = C → 0 ≤ p.η → p.η ≤ η₀ → Mixing p := by
  obtain ⟨η,hη,h20,B,hB⟩ := permutation_l1 C hc
  refine ⟨η,hη,h20,?_⟩
  intro p hC h0 hη' δ hd
  obtain ⟨T,hT⟩ := exists_nat_gt (1/δ+1)
  refine ⟨B+T+2,?_⟩
  intro b hf hb n hn t hz
  have he : Even b := by
    obtain ⟨k,hk,_,rfl⟩ := hf
    exact even_two.pow_of_ne_zero (by omega)
  have hr := has_room h0 (hη'.trans h20) hf hn
  have hh := height_large p (hC.symm ▸ hc) b
  have hu := (error_by_fourier p b n t).trans (hB p hC h0 hη' b hf (by omega) n hn t hz)
  rw [order_card (by omega) he hn hr hz] at hu
  have hscale : 1 ≤ δ * ((b:ℝ)-1) := by
    rw [mul_comm,← div_le_iff₀ hd]
    linarith [show (T:ℝ) ≤ b by exact_mod_cast (by omega : T ≤ b)]
  rw [token_formula (by omega) he hh hn hr hz,abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ (b:ℝ)^(b-exteriorSize p b) by positivity),
    mainPerInjection,← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (hu.trans (le_mul_of_one_le_left (by positivity) hscale))
    (by positivity)

end Niceness.Audit.Joint

#print axioms Niceness.Audit.Joint.mixing_exponential
