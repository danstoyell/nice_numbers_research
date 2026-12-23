import UpperSlopeEnergy

/-! A finite first-moment bound for the translated linear windows. -/
namespace Niceness.Audit.UpperSlope
open Finset Upper AuxNiceness.C3.Cost.Mid
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {τ η : ℝ} {R W T P Q K s S D p m d : ℕ}

theorem threshold {x : ℝ} (ep : 0<η) (xp : 0≤x) (hp : 0<p) :
    η^p*x ≤ η^p*η + η*x^p := by
  rcases le_total x η with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ',pow_succ x,mul_assoc]
  gcongr

theorem moment {ω : ℕ → ℝ} {F : ℕ → ℕ → ℕ → ℝ} (ep : 0<η) (hp : 0<p)
    (n : ∀ y, 0 ≤ ω y) (mass : ∑ y ∈ range W, ω y ≤ 2*W)
    (fp : ∀ y j i, 0 ≤ F y j i)
    (bound : (∑ y ∈ range W, ω y * (∑ j ∈ range T, ∑ i ∈ range T, F y j i ^ p))
      ≤ W * (T:ℝ)^2 * η^p) :
    (∑ y ∈ range W, ω y * (∑ j ∈ range T, ∑ i ∈ range T, F y j i))
      ≤ W * (T:ℝ)^2 * (3*η) := by
  have h (y : ℕ) (_ : y ∈ range W) : η^p*(ω y*(∑ j ∈ range T, ∑ i ∈ range T, F y j i)) ≤
      ω y * ((T:ℝ)^2 * (η^p*η)) + η*(ω y*(∑ j ∈ range T, ∑ i ∈ range T, F y j i ^ p)) := by
    rw [mul_left_comm, mul_left_comm η,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (n y)
    have t := sum_le_sum (s:=range T) fun j _ =>
      sum_le_sum (s:=range T) fun i _ => threshold ep (fp y j i) hp
    simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at t
    simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm] using t
  apply le_of_mul_le_mul_left _ (pow_pos ep p)
  rw [mul_sum]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right mass (by positivity :
    0 ≤ (T:ℝ)^2*(η^p*η))) (mul_le_mul_of_nonneg_left bound ep.le)).trans_eq (by ring)

variable [NeZero K] [NeZero Q]

def magnitude (z : ∀ y : ℕ, Blocks P Q K s (↑(p+y:ℕ))) (R m d : ℕ) (f : ZMod K → ℂ)
    (y j i : ℕ) := magAE R (Upper.row Q (List.ofFn fun u => (z y).block u i j)
      (Upper.slope (lift P (↑(p+y:ℕ)) i)) (Upper.slope (lift P (↑(p+y:ℕ)) j)) f
      (Upper.first P Q K ((p+y:ℕ):ℤ) i) (Upper.second R P Q K m d ((p+y:ℕ):ℤ) i)
      (Upper.first P Q K ((p+y:ℕ):ℤ) j) (Upper.second R P Q K m d ((p+y:ℕ):ℤ) j))

theorem cell_mean (z : ∀ y : ℕ, Blocks P Q K s (↑(p+y:ℕ))) (w : Window S P Q (R^20))
    (cell : Upper.Cell R P W (m*d)) (cuts : Controlled z (Upper.weight R P (m*d) p) R W τ)
    (pd : Dyadic P) (qd : Dyadic Q) (rd : Dyadic R)
    (sr : S^1000 ≤ R) (ks : K ≤ S) (ws : ∀ y ∈ range W, ∀ u, (z y).W u ≤ S)
    (mf : ¬ R ∣ m) (df : ¬ R ∣ d)
    (hd : Q=K*D) (hs : 0<s) (tl : 1/(S:ℝ) ≤ τ) (tu : τ≤1)
    {f : ZMod K → ℂ} (hf : boundedAE f) (hv : Dual.gowersNorm (s+2) f ≤ τ)
    (ep : 0<η) (small : coefficient s * τ ≤ η^(2^s)) :
    (∑ y ∈ range W, Upper.weight R P (m*d) p y *
      (∑ j ∈ range (R^20), ∑ i ∈ range (R^20), magnitude z R m d f y j i))
    ≤ W * ((R^20:ℕ):ℝ)^2 * (3*η) := by
  have h := cell_energy z w cell cuts pd qd rd sr ks ws mf df hd hs tl tu hf hv
  apply moment ep (by positivity : 0 < (2:ℕ)^s)
    (fun y => Upper.weight_pos _ _ _ _ _) (cell.mass p)
    (fun _ _ _ => by unfold magnitude magAE;positivity)
  exact h.trans (mul_le_mul_of_nonneg_left small (by positivity))

end
end Niceness.Audit.UpperSlope

#print axioms Niceness.Audit.UpperSlope.cell_mean
