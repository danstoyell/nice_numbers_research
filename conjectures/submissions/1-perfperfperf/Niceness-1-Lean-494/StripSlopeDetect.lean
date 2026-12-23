import UpperSlopeAux

/-! Simultaneous coefficient tests on the long strip. Unlike the paired
case the quadratic denominator can exceed the number of roots. -/
noncomputable section
namespace Niceness.Audit.StripSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 8000

variable {X a c : ℝ} {N : ℕ} {S : Finset ℕ}

def Detected (X Y a : ℝ) := ∃ q : ℕ, 0<q ∧ (q:ℝ) ≤ X^150 ∧ NearInteger (q*a) (1/Y)

theorem detect (hl : 1000≤X) (ht : X^500 ≤ N) (hs : S ⊆ range N)
    (hit : ∀ i ∈ S, NearInteger (quadratic a c 0 i) (2/X^300))
    (hd : (N:ℝ) ≤ X^8*S.card) : Detected X ((N:ℝ)^2) a ∧ Detected X N c := by
  have hx : 100≤X := by linarith
  have xp : 0<X := by linarith
  have np : 0<(N:ℝ) := (pow_pos xp _).trans_le ht
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (grow hx (by decide : 8≤22)) (Nat.cast_nonneg _))
  obtain ⟨q,qp,qu,p,h⟩ := crowded hl ht hs hit hd'
  refine ⟨⟨q,qp,qu.trans (grow hx (by decide)),p,?_⟩,?_⟩
  · exact h.trans (one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith [bigpower hx (by decide : 1≤24)])))
  have lin (i : ℕ) (hi : i ∈ S) : NearInteger ((q*c)*i+0) (3/X^24) := by
    obtain ⟨k,hk⟩ := hit i hi
    refine ⟨q*k-p*i^2,?_⟩
    have in' : (i:ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp (hs hi)).le
    rw [show q*c*i+0-((q*k-p*i^2:ℤ):ℝ) =
      q*(quadratic a c 0 i-k)-(q*a-p)*(i:ℝ)^2 by unfold quadratic;push_cast;ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,Nat.abs_cast,abs_pow,Nat.abs_cast]
    apply (add_le_add (mul_le_mul qu hk (abs_nonneg _) (by positivity))
      (mul_le_mul h (pow_le_pow_left₀ (Nat.cast_nonneg _) in' 2) (by positivity) (by positivity))).trans
    field_simp
    linarith only [grow hx (by decide : 1 ≤ 136),hl]
  have z : 128*(X^8)^2*(3/X^24) ≤ 1 := by
    field_simp
    linarith only [grow hx (by decide : 1 ≤ 8),hl]
  obtain ⟨r,rp,ru,hr⟩ := sharp (bigpower hx (by decide : 1≤8))
    ((absorb hx (by norm_num : (4:ℝ)≤100) (by decide : 8<500)).trans ht)
    (by positivity) z hs hd lin
  obtain ⟨k,hk⟩ := hr
  refine ⟨r*q,by positivity,?_,k,?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul ru qu (by positivity) (by positivity)).trans
    rw [mul_assoc,← pow_add];exact absorb hx (by norm_num) (by decide)
  rw [Nat.cast_mul,mul_assoc]
  exact hk.trans (div_le_div_of_nonneg_right z np.le)

end Niceness.Audit.StripSlope
