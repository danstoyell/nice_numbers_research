import UpperTargetRim
import UpperSlopeMean

/-! # Weighted linearization of all the factors together -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {R P Q K W S D m d p i j z s : ℕ} {τ : ℝ}

def linearFour (P Q R p m d : ℕ) [NeZero Q] (l : Fin s → Band)
    (f : ZMod K → ℂ) (y j i : ℕ) :=
  row Q (List.ofFn fun u => (l u).win P (loc p y) (step R (m*d)) i j)
    (slope (root P p y i)) (slope (root P p y j)) f
    (first P Q K (loc p y) i) (second R P Q K m d (loc p y) i)
    (first P Q K (loc p y) j) (second R P Q K m d (loc p y) j)

variable [NeZero Q]

theorem linear_eq (l : Fin s → Band) (f : ZMod K → ℂ) (y j i : ℕ) (z : ℤ) :
    linearFour P Q R p m d l f y j i z =
    (∏ u : Fin s, ((l u).win P (loc p y) (step R (m*d)) i j).val z) *
      (pair Q f (root P p y i) (step R (m*d)) z *
       conj (pair Q f (root P p y j) (step R (m*d)) z)) := by
  have ha (t : ℕ) : first P Q K (loc p y) t = phase K Q (root P p y t) := by
    unfold first phase root UpperSlope.lift
    push_cast
    rfl
  have hb (t : ℕ) : second R P Q K m d (loc p y) t =
      phase K Q (root P p y t + step R (m*d)) := by
    unfold second phase root UpperSlope.lift step
    push_cast
    ring
  simp only [linearFour,row,nuisance,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    ha,hb,target_four]

theorem Fit.four_near (h : Fit R P W (m*d) p S τ) (ht : Target R P Q K D)
    {l : Fin s → Band} (hl : ∀ u, (l u).Valid R P Q K S)
    {f : ZMod K → ℂ} (hf : boundedAE f)
    (hi : i ∈ range (R^20)) (hj : j ∈ range (R^20)) (hz : z ∈ range R) :
    Near W (weight R P (m*d) p) τ (s+4)
      (fun y => originalFour P Q l f (loc p y) (step R (m*d)) j i z)
      (fun y => linearFour P Q R p m d l f y j i z) := by
  have hp := weight_pos R P (m*d) p
  have hn := Near.prod hp (fun u => h.band (hl u) hi hj hz) univ
  simp only [card_univ,Fintype.card_fin] at hn
  simp only [linear_eq,originalFour]
  exact Near.mul hp hn (Near.mul hp (h.pair_near ht hi hz hf)
    (h.pair_near ht hj hz hf).conjugate)

end Niceness.Audit.Upper
