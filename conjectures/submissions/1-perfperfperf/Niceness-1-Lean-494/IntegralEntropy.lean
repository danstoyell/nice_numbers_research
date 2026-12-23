import IntegralNet

/-!
# Entropy of the combined dual functions

For each fixed precision and each entropy rate, use a fixed block size
which is a power of two. It divides all sufficiently large bases in the
family. The finite code consists of a location and a quantized value in
every block, independently for each nonempty cube vertex.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real

variable {G I J : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Fintype J] [Nonempty J]
  {Q : Finset ℂ}

structure Cover (A : Finset (G → ℂ)) (t : ℕ) (δ : ℝ) : Prop where
  zero : 0 ∈ A
  bounded : ∀ u ∈ A, Energy.Bounded u
  covers : ∀ j ≤ t, ∀ f : G → ℂ, Energy.Bounded f → ∃ u ∈ A,
    ∑ x, ‖Dual.dual j f x - u x‖ ≤ Fintype.card G * δ

open Classical in
def allNet (E : I × J ≃ G) (Q : Finset ℂ) (t : ℕ) : Finset (G → ℂ) :=
  insert 0 ((range (t+1)).biUnion (net E Q))

theorem allNet_size (E : I × J ≃ G) (hQ : Q.Nonempty) (t : ℕ) :
    (allNet E Q t).card ≤ (t+2) * ((Fintype.card J * Q.card)^Fintype.card I)^(2^t) := by
  classical
  let P := (Fintype.card J * Q.card)^Fintype.card I
  have hP : 1 ≤ P := pow_pos (Nat.mul_pos Fintype.card_pos (card_pos.mpr hQ)) _
  have hU : ((range (t+1)).biUnion (net E Q)).card ≤ (t+1) * P^(2^t) := by
    refine (card_biUnion_le_card_mul _ _ (P^(2^t)) ?_).trans_eq ?_
    · intro j hj
      exact (net_size E Q j).trans (Nat.pow_le_pow_right hP
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))))
    · rw [card_range]
  have hp : 1 ≤ P^(2^t) := one_le_pow₀ hP
  unfold allNet
  refine (card_insert_le _ _).trans ?_
  rw [show t+2=t+1+1 from rfl, add_mul (t+1), one_mul]
  exact Nat.add_le_add hU hp

theorem allNet_cover (E : I × J ≃ G) (hQ : ∀ q ∈ Q, ‖q‖ ≤ 1)
    {η : ℝ} (hη : 0 < η)
    (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ q ∈ Q, ‖z-q‖ ≤ η)
    (t : ℕ)
    (hbig : (2 * Fintype.card J * (Fintype.card J : ℝ)^(2^t))^2 ≤
      (Fintype.card G : ℝ) * η^2) :
    Cover (allNet E Q t) t (2 * (2:ℝ)^t * η) := by
  classical
  refine ⟨mem_insert_self _ _,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact fun _ => by simp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    exact net_bound E hj
  · intro j hj f hf
    have hs : (faces j).card ≤ 2^t := by
      refine card_erase_le.trans ?_
      rw [card_univ, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hj
    have hJ : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
    obtain ⟨u,hu,hu'⟩ := net_covers (j := j) E hQ hη hq (by
      apply le_trans _ hbig
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hs) (by positivity)) _) hf
    refine ⟨u,mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),hu⟩),hu'.trans ?_⟩
    have hs' : ((faces j).card : ℝ) ≤ (2:ℝ)^t := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ Fintype.card G * η)]

theorem block_size (q : ℕ) (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, log ((2:ℝ)^k*q) ≤ δ*2^k := by
  let t := δ/2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((log q - log t)/t)
  have hpow : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h := (div_lt_iff₀ ht).mp (hk.trans hpow)
  have hl := log_le_sub_one_of_pos (show 0 < t*(2:ℝ)^k by positivity)
  rw [log_mul ht.ne' (by positivity)] at hl
  refine ⟨k,?_⟩
  rw [log_mul (by positivity) (by positivity)]
  unfold t at *
  linarith

theorem allNet_entropy (E : I × J ≃ G) (hQ : Q.Nonempty) (t : ℕ)
    {δ : ℝ}
    (hsmall : log (t+2 : ℝ) ≤ δ/2 * Fintype.card G)
    (hblock : log ((Fintype.card J:ℝ)*Q.card) ≤ (δ/2/(2:ℝ)^t)*Fintype.card J) :
    log (allNet E Q t).card ≤ δ * Fintype.card G := by
  have he : (Fintype.card G : ℝ) = Fintype.card I * (Fintype.card J : ℝ) := by
    exact_mod_cast (Fintype.card_congr E).symm.trans (Fintype.card_prod I J)
  have hA : 0 < ((allNet E Q t).card:ℝ) := by
    classical
    exact_mod_cast card_pos.mpr (show (allNet E Q t).Nonempty from ⟨0,mem_insert_self _ _⟩)
  have hp : (0:ℝ) < Q.card := by exact_mod_cast card_pos.mpr hQ
  have hJ : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hbig := log_le_log hA (Nat.cast_le.mpr (allNet_size E hQ t))
  push_cast at hbig
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hbig
  push_cast at hbig
  have hb := mul_le_mul_of_nonneg_left hblock
    (by positivity : (0:ℝ) ≤ 2^t * (Fintype.card I : ℝ))
  rw [he] at hsmall ⊢
  have hf : (2:ℝ)^t * Fintype.card I * (δ/2/2^t * Fintype.card J) =
      δ/2 * (Fintype.card I * (Fintype.card J : ℝ)) := by field_simp
  rw [hf] at hb
  linarith

end Niceness.Audit.Circle
