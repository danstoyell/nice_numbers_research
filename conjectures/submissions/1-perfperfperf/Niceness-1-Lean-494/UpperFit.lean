import UpperTaylor
import UpperArc
import UpperSlopeIntegrate

/-! # Controlling the nuisance cuts on the retained cell -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

structure Fit (R P W c p S : ℕ) (τ : ℝ) extends Cell R P W c where
  inside : p + W ≤ P
  active : R ≤ c
  size : S ≤ R
  lower : 8/(R:ℝ) ≤ τ
  upper : τ ≤ 1/128

def step (R c : ℕ) : ℤ := ↑(R^23 * c : ℕ)
def loc (p y : ℕ) : ℤ := ↑(p+y : ℕ)

namespace Fit

variable {R P W c p S K Q s i j z : ℕ} {τ : ℝ} {b : Band}

theorem rise (h : Fit R P W c p S τ) : |(step R c:ℝ)| ≤ reach R := by
  simpa only [step,Int.cast_natCast] using h.toCell.jump

theorem tl (h : Fit R P W c p S τ) : 1/(R:ℝ) ≤ τ :=
  (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8) (Nat.cast_nonneg R)).trans h.lower

theorem anchor (h : Fit R P W c p S τ) (b : Band) (hi : i ∈ range (R^20))
    (hj : j ∈ range (R^20)) {y : ℕ} (hy : y < W) :
    |(b.anchor P (loc p y) i j:ℝ)| ≤ total P R :=
  h.toCell.lift (show p+y<P by have := h.inside;omega)
    (by split <;> first | exact mem_range.mp hi | exact mem_range.mp hj)

theorem rim (h : Fit R P W c p S τ) (hb : b.Valid R P Q K S)
    (i j z : ℕ) : Rim R P W c p
      (fun y => b.actual P (loc p y) (step R c) i j z) := by
  let a := (p:ℝ) + P*(if b.other then j else i : ℕ) + b.hop (step R c) + z
  have he (y : ℕ) : b.actual P (loc p y) (step R c) i j z = ((y:ℝ)+a)^b.a/b.D := by
    unfold Band.actual Band.base Band.anchor UpperSlope.lift loc a
    push_cast
    congr 2
    ring
  simp_rw [he]
  rcases hb.kind with ⟨ha,hd⟩ | ⟨ha,hd,_⟩
  · rw [ha]
    exact h.toCell.square h.active hd _ _
  · rw [ha]
    exact h.toCell.cubic hd _ _

theorem close (h : Fit R P W c p S τ) (hb : b.Valid R P Q K S)
    (hi : i ∈ range (R^20)) (hj : j ∈ range (R^20)) (hz : z ∈ range R)
    {y : ℕ} (hy : y < W) :
    let w := b.win P (loc p y) (step R c) i j
    |w.slope*z + w.offset - b.actual P (loc p y) (step R c) i j z| ≤ τ := by
  have hz' : |((z:ℤ):ℝ)| ≤ R := by simpa using (Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hz).le)
  simpa only [Int.cast_natCast] using b.close h.toCell hb h.size (h.anchor b hi hj hy)
    h.rise hz' h.lower

theorem controlled (h : Fit R P W c p S τ) {l : Fin s → Band}
    (hl : ∀ u, (l u).Valid R P Q K S) :
    UpperSlope.Controlled (p := p) (fun y => blocks l hl (loc p y) (step R c))
      (weight R P c p) R W τ := by
  intro u i hi j hj
  apply h.toCell.cuts h.tl h.upper
  intro z hz
  exact ⟨_,h.rim (hl u) i j z,fun _ hy => h.close (hl u) hi hj hz hy⟩

end Fit
end Niceness.Audit.Upper
