import ParticleMode

/-! Expansion of a full collection of sparse copies with coefficients
independent of every outer variable and of every shift path. -/
noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3 AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {J b n s : ℕ}

def smoothGroup (J b : ℕ) (f : I → ℕ → ℂ) (X : I → ℤ → ℝ) (z : ℤ) :=
  ∏ i, soft J b (f i) (X i z)

abbrev Picks (I : Type) (n M : ℕ) := Path n × I → Slot M

def coef (J b : ℕ) (f : I → ℕ → ℂ) (a : Picks I n (J*b)) :=
  ∏ i, value J b (f i.2) (parity i.1) (a i)

def mode {M : ℕ} (a : Picks I n M) (i : Path n × I) :=
  num (parity i.1) (a i)

def phase (b : ℕ) (X : I → ℤ → ℝ) (k : Path n × I → ℤ)
    (us : List ShiftAE) (z : ℤ) :=
  ∑ i, k i * (X i.2 (z + offset i.1 us) / b)

theorem phase_sum {A : Type} (t : Finset A) (f : A → ℝ) :
    (∏ i ∈ t, turnZ (f i)) = turnZ (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => simp [turnZ]
  | @insert i t h ih => rw [prod_insert h,sum_insert h,turn_add,ih]

theorem expand (J b n : ℕ) (f : I → ℕ → ℂ) (X : I → ℤ → ℝ) (us : List ShiftAE) (z : ℤ) :
    points n us (smoothGroup J b f X) z =
      ∑ a : Picks I n (J*b), coef J b f a * turnZ (phase b X (mode a) us z) := by
  unfold points smoothGroup
  simp only [map_prod,unfold_soft]
  rw [← Fintype.prod_prod_type (fun p : Path n × I =>
    ∑ a : Slot (J*b), value J b (f p.2) (parity p.1) a *
      turnZ (num (parity p.1) a * (X p.2 (z + offset p.1 us) / b))),Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,phase_sum]
  rfl

theorem groupMass (jp : 0<J) (bp : 0<b) (hs : J*b ≤ 2^s) {f : I → ℕ → ℂ}
    (hf : ∀ i j, ‖f i j‖ ≤ 1) (n : ℕ) :
    ∑ a : Picks I n (J*b), ‖coef J b f a‖ ≤ (b*(1280*((s:ℝ)+1)))^(2^n*Fintype.card I) := by
  simp only [coef,norm_prod]
  rw [← Fintype.prod_sum (fun i : Path n × I => fun a : Slot (J*b) =>
    ‖value J b (f i.2) (parity i.1) a‖)]
  apply (prod_le_prod₀ (s:=univ) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun (i : Path n × I) _ => value_mass jp bp hs (hf i.2) (parity i.1))).trans_eq
  simp [Progression.Path,Fintype.card_fun]

end Niceness.Audit.Particle
