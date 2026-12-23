import WordCut
import WeylMasked
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint Audit.Weyl

variable {b w m l Q : ℕ} {f g : Masks} {p : Params}

def fixedEnds (b w m l : ℕ) (f g : Masks) (n : ℕ) :=
  outer b w m f (n^2) * outer b w l g (n^3)

def response (b w m l : ℕ) (f g : Masks) (r : ℕ × ℕ) :=
  ∑ n ∈ A b, fixedEnds b w m l f g n *
    weightPair (b^m) (b^l) (middle b w m (n^2)) (middle b w l (n^3)) r

theorem response_cap (hb : 0 < b) (hf : cap b f) (hg : cap b g)
    (r : ℕ × ℕ) : ‖response b w m l f g r‖ ≤ (A b).card := by
  unfold response
  apply (norm_sum_le _ _).trans
  have bound (u : Masks) (h : cap b u) (j x : ℕ) : ‖outer b w j u x‖ ≤ 1 := by
    rw [outer,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cap_digits hb h _ _)).trans
      (cap_digits hb (f := fun i => u (w+j+i)) (fun i => h (w+j+i)) _ _)
  simp only [fixedEnds,weightPair,tone,norm_mul,C3.turn_norm,mul_one]
  apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ =>
    (mul_le_of_le_one_left (norm_nonneg _) (bound f hf m (n^2))).trans
      (bound g hg l (n^3)))).trans
  simp

theorem response_saves (hf : b ∈ powTwoFamily) (hb : 400000000 ≤ b)
    (hbase : exp (100000000*b) ≤ (Q:ℝ)) (hw : 10*w ≤ rootLen b)
    (hl : ∀ n ∈ A b, len b (n^2) = w+m+w ∧ len b (n^3) = w+l+w)
    (h₂ : cap b f) (h₃ : cap b g) (u v : Rows b Q depth)
    (hu : u.size = b^m) (hv : v.size = b^l) :
    Rows.Saving u v (response b w m l f g) (A b).card := by
  intro X hx r _ _ h
  rw [hu,hv] at h
  have he : exp b ≤ (X:ℝ) := (exp_le_exp.mpr (show (b:ℝ) ≤ 100000000*b by
      linarith [Nat.cast_nonneg (α := ℝ) b])).trans (hbase.trans (by exact_mod_cast hx))
  simpa only [response,fixedEnds,weightPair,tone,← mul_assoc] using
    masked_average hf hb hw hl he h h₂ h₃

theorem row_identity (hb : 0 < b) (f g : Masks) (m l w : ℕ)
    (F G : ℕ → ℂ) :
    (∑ r ∈ range (b^m) ×ˢ range (b^l),
      (fourierAL (b^m) F r.1 * fourierAL (b^l) G r.2) * response b w m l f g r) =
    ∑ n ∈ A b, fixedEnds b w m l f g n *
      (F (middle b w m (n^2)) * G (middle b w l (n^3))) := by
  simp only [response,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have h₂ : middle b w m (n^2) < b^m := Nat.mod_lt _ (by positivity)
  have h₃ : middle b w l (n^3) < b^l := Nat.mod_lt _ (by positivity)
  rw [← invert_two h₂ h₃ F G,mul_sum]
  apply sum_congr rfl
  intro r _
  ring

end Niceness.SparseWork
