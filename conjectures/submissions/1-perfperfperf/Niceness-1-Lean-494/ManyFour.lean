import ManyCorners
import PairedCell

/-! # Structured elimination directly on the four lifted copies -/
noncomputable section
namespace Niceness.Audit.Many
open Finset AuxNiceness.C3.Cost.Mid
open scoped ComplexConjugate BigOperators

variable {b r s R M : ℕ} [NeZero b] {I T : Finset (Fin b)} {f : Family b}
    {W F G : ℤ → ℂ} {C : ℝ} {U : Type} [Fintype U] [Nonempty U] {H : U → ℤ}

def copies (b s : ℕ) (x P h v : ℤ) (I : Finset (Fin b)) (i : Vertex × I) :=
  argument b s (x+move h v i.1) P i.2.val

def masks (f : Family b) (I : Finset (Fin b)) (i : Vertex × I) (d : Fin b) :=
  signed i.1 (f i.2.val d)

theorem four_factors (s : ℕ) (x P h v z : ℤ) (I : Finset (Fin b)) (f : Family b) (W : ℤ → ℂ) :
    fourAB (fun n => W n * factors s I f n) (x+P*z) h v =
      (∏ i : Vertex × I, masks f I i (readDigit b (copies b s x P h v I i) z)) *
        fourAB W (x+P*z) h v := by
  rw [four_expand,four_expand]
  conv_rhs => lhs; rw [Fintype.prod_prod_type]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have eq (i : Fin b) :
      readDigit b (argument b s (x+move h v j) P i) z =
        readDigit b (argument b s 0 1 i) (x+move h v j+P*z) := by
    rw [readDigit,arg_eval]
    rfl
  unfold factors
  simp only [masks,copies,eq]
  rw [←prod_attach]
  unfold signed
  split <;> simp [map_prod,mul_comm]

omit [NeZero b] in
theorem Localized.four_window (hw : Localized r s T W) (hI : ∀ i ∈ I, i ∉ T)
    (x P h v : ℤ) :
    FloorRow.Window (copies b s x P h v I)
      (Function.support (fun z => fourAB W (x+P*z) h v)) (1/2^(Depth.totalDirections r+3)) :=
  hw.window (fun i : Vertex × I => i.2.val) (fun i => hI _ i.2.property)
    (fun i => x+move h v i.1) (fun _ => P) (fun i _ hz => four_nonzero hz i.1)

theorem four_mixed {p : LawAE} (hs : Samples p H)
    (hR : 0 < R) (hM : 4*(M:ℝ)/R ≤ 1) (hh : ∀ u, |H u| ≤ (M : ℤ))
    (hF : unitAE F) (hw : Localized r s T W) (hI : ∀ i ∈ I, i ∉ T)
    (hC : 0 ≤ C) (hf : ∀ i ∈ I, Cost r C (f i))
    (l : List (StageAE R)) (hl : l ≠ [])
    (he : endpoint (4 + Depth.totalDirections r) * (4*M/R) ≤ 1)
    (x P h v : ℤ) (hG : ∀ z : ℤ, fourAB G (x+P*z) h v =
      fourAB (fun n => W n * factors s I f n) (x+P*z) h v * fullAE F l z) :
    let k := 4 + Depth.totalDirections r
    let n := k + l.length
    ‖𝔼 z : Fin R, fourAB G (x+P*z.val) h v‖ ^ (2^n) ≤
      (C ^ (4*I.card))^(2^n) *
        (cubeAE R (List.replicate k p ++ l.map StageAE.law) F +
          2^k * billAF l (k*M) + 4^(2^l.length) * (endpoint k * (4*M/R))) := by
  intro k n
  let A := fun z => fourAB W (x+P*z) h v
  have hmask : Row.Mask (fun _ : Unit => A) (Function.support A) :=
    ⟨fun _ _ => hw.four_bound _ _ _,fun _ z hz => not_not.mp hz⟩
  have hcost (i : Vertex × I) : Cost r C (masks f I i) := signed_cost (hf _ i.2.property) i.1
  have hm := mixed_local hs (fun i : Vertex × I => arg_degree s (x+move h v i.1) P i.2.val)
    (hw.four_window hI x P h v) hR hM hh hF (hw.four x P h v) hmask le_rfl hC hcost l hl he
  have hcard : Fintype.card (Vertex × I) = 4*I.card := by
    simp [Vertex,Fintype.card_prod]
  simp only [hcard,mul_one] at hm
  simp only [hG,four_factors,mul_assoc]
  exact hm

end Niceness.Audit.Many
