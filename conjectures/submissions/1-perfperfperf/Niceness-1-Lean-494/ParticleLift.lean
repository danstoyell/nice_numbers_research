import ParticleEdges
import ParticleTotal
import ManyScaled

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3.Cost.Mid Many PairedLayout
open scoped Classical ComplexConjugate

variable {b s L u t j a n d v : ℕ} [NeZero b]
    {I : Finset (Fin b)} {S : Finset ℕ} {τ : ℝ} {ps : ℕ → List LawAE}

theorem movement (l : Scale L u) (bp : 0 < b) (hd : d < (R b u)^5) (hv : v < Y b u)
    (i : Vertex) : |(move (P₀ b L u*d:ℕ) v i:ℝ)| ≤ 2*(P₀ b L u:ℝ)*(R b u:ℝ)^5 := by
  have za := Nat.mul_le_mul_left (P₀ b L u) hd.le
  have yp : Y b u ≤ P₀ b L u := Nat.le_of_dvd (pow_pos bp _) (l.cell b)
  have zb : v ≤ P₀ b L u*(R b u)^5 :=
    hv.le.trans (yp.trans (Nat.le_mul_of_pos_right _ (pow_pos (pow_pos bp _) _)))
  have z : (move (P₀ b L u*d:ℕ) v i:ℤ) ≤ 2*((P₀ b L u*(R b u)^5:ℕ):ℤ) := by
    unfold move;split_ifs <;> omega
  have e : (0:ℤ) ≤ move (P₀ b L u*d:ℕ) v i := by unfold move; split_ifs <;> omega
  rw [abs_of_nonneg (by exact_mod_cast e)]
  rw [mul_assoc (2:ℝ)]
  exact_mod_cast z

def slope (b L u j a t x : ℕ) := j*(x:ℝ)^(j-1)/PairedLayout.Q b L u a t

set_option maxHeartbeats 800000 in
theorem lifted (p : Pick L u j a t) (hb : 1000 ≤ b) (hl : L ≤ b)
    (hw : 32*t*charge n ≤ u) (hc : 10*(2^n*Fintype.card (Vertex × I)) ≤ t)
    (hs : S ⊆ range (P b L u)) (hn : ∀ x ∈ S, (ps x).length = n)
    (hτ : 1 / ((b^t:ℕ):ℝ) ≤ τ)
    (hp : ∀ x ∈ S, ∀ q ∈ ps x, Spread (b^t*b^u) τ q)
    (hd : d < (R b u)^5) (hv : v < Y b u)
    (hI : I ⊆ strip b s L u) {f : Family b} (hf : ∀ i, Contour.Bounded (f i))
    (m : ℤ) (hm : m ≠ 0) (hm' : m.natAbs ≤ (b^t)^4) :
    ∑ x ∈ S, sparse (R b u) (slope b L u j a t x) m (ps x)
      (smoothGroup ((b^(4500*u))^4) b (values f I)
        (input s (P b L u) (P₀ b L u*d:ℕ) v I x)) ≤
      ((b^t:ℕ):ℝ)*((P b L u:ℝ)/((b^t:ℕ):ℝ)^32) := by
  have bp : 0<b := by omega
  have e (i : Vertex × I) : (P b L u:ℝ)^2 ≤ ((b^place s i.2.val:ℕ):ℝ)*b := by
    exact_mod_cast (range_low bp (hI i.2.property)).trans (Nat.le_mul_of_pos_right _ bp)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass_cost hb le_rfl hc) (by positivity))
  exact scaled_smoothed (I:=Vertex × I) (b:=b) (ps:=ps) (Z:=b^t*b^u) (X:=input s (P b L u) (P₀ b L u*d:ℕ) v I) (v:=fun i => (move (P₀ b L u*d:ℕ) v i.1:ℝ)) (D:=fun i => ((b^place s i.2.val:ℕ):ℝ)) p hb hl hw (by omega) hs hn (Nat.le_mul_of_pos_left _ (by positivity))
    hτ hp hm hm' (fun i => movement p.toScale bp hd hv i.1) e (caps hf I)
    (fun x _ i z => input_eq hI _ _ x _ i z)

end Niceness.Audit.Particle
