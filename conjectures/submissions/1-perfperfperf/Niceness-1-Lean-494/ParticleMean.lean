import ParticleExpand
import ManyPathDetect

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3 AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate
variable {I : Type} [Fintype I] {n b J R : ℕ}

theorem path_sum {A : Type} (ps : List LawAE)
    (t : Finset A) (w : A → ℝ) (f : A → List ShiftAE → ℝ) :
    pathAvg ps (fun us => ∑ i ∈ t, w i*f i us) =
      ∑ i ∈ t, w i*pathAvg ps (f i) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [pathAvg]
    have e (u) := ih (fun i l => f i (u::l))
    simp_rw [e]
    exact p.sum t w (fun i u => pathAvg ps (fun l => f i (u::l)))

theorem path_mono {f g : List ShiftAE → ℝ} (ps : List LawAE)
    (h : ∀ us, f us ≤ g us) : pathAvg ps f ≤ pathAvg ps g := by
  induction ps generalizing f g with
  | nil => exact h []
  | cons p ps ih =>
    rw [pathAvg,pathAvg]
    exact p.mono fun _ _ _ _ => ih (fun _ => h _)

def single (b R : ℕ) (α : ℝ) (a : ℤ) (X : I → ℤ → ℝ)
    (k : Path n × I → ℤ) (us : List ShiftAE) :=
  ‖∑ z ∈ range R, turnZ ((a:ℝ)*α*z + phase b X k us z)‖/R

theorem split_norm {A : Type} [Fintype A] (c : A → ℂ) (V : A → ℕ → ℝ)
    (t : ℕ → ℝ) (R : ℕ) :
    ‖∑ z ∈ range R, turnZ (t z) * ∑ i, c i * turnZ (V i z)‖ / R ≤
      ∑ i, ‖c i‖*(‖∑ z ∈ range R, turnZ (t z+V i z)‖/R) := by
  have e (i : A) (z : ℕ) : turnZ (t z) * (c i * turnZ (V i z)) =
      c i * turnZ (t z+V i z) := by rw [turn_add,mul_left_comm]
  simp_rw [mul_sum,e]
  rw [sum_comm]
  simp only [← mul_sum,div_eq_mul_inv,← mul_assoc,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul] using norm_sum_le univ (fun i => c i * ∑ z ∈ range R, turnZ (t z+V i z))

theorem estimate (f : I → ℕ → ℂ) (X : I → ℤ → ℝ)
    (J b R n : ℕ) (α : ℝ) (a : ℤ) (us : List ShiftAE) :
    Progression.freq R α a (points n us (smoothGroup J b f X)) ≤
      ∑ i : Picks I n (J*b), ‖coef J b f i‖*single b R α a X (mode i) us := by
  unfold Progression.freq
  simp_rw [expand]
  exact split_norm (fun i : Picks I n (J*b) => coef J b f i)
    (fun i z => phase b X (mode i) us z) (fun z => (a:ℝ)*α*z) R

theorem expanded (f : I → ℕ → ℂ) (X : I → ℤ → ℝ)
    (J b R n : ℕ) (α : ℝ) (a : ℤ) (ps : List LawAE) (hl : ps.length = n) :
    sparse R α a ps (smoothGroup J b f X) ≤
      ∑ i : Picks I n (J*b), ‖coef J b f i‖ * pathAvg ps (single b R α a X (mode i)) := by
  rw [sparse,at_points,hl,← path_sum]
  apply path_mono
  exact estimate f X J b R n α a

theorem averaged (jp : 0<J) (bp : 0<b) {s : ℕ} (hs : J*b ≤ 2^s)
    {f : I → ℕ → ℂ} (hf : ∀ i j, ‖f i j‖ ≤ 1)
    (X : ℕ → I → ℤ → ℝ) (α : ℕ → ℝ) (a : ℤ)
    (S : Finset ℕ) (ps : ℕ → List LawAE) (hl : ∀ x ∈ S, (ps x).length = n)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ k : Path n × I → ℤ, (∀ i, (k i).natAbs ≤ J*b) →
      (∑ x ∈ S, pathAvg (ps x) (single b R (α x) a (X x) k)) ≤ D) :
    ∑ x ∈ S, sparse R (α x) a (ps x) (smoothGroup J b f (X x)) ≤
      (b*(1280*((s:ℝ)+1)))^(2^n*Fintype.card I)*D := by
  apply (sum_le_sum (fun x hx => expanded f (X x) J b R n (α x) a (ps x) (hl x hx))).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (groupMass jp bp hs hf n) hd)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h (mode i) (fun _ => num_le _ _)) (norm_nonneg _)

end Niceness.Audit.Particle
