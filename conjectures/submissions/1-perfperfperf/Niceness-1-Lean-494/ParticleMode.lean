import ParticlePath
import ParticleError

noncomputable section
namespace Niceness.Audit.Particle
open Finset Progression AuxNiceness.C3
open scoped Classical ComplexConjugate

abbrev Slot (M : ℕ) := Fin M × Fin M
def num {M : ℕ} (e : Bool) (a : Slot M) : ℤ :=
  if e then (a.2.val:ℤ)-a.1.val else (a.1.val:ℤ)-a.2.val

def value (J b : ℕ) (f : ℕ → ℂ) (e : Bool) (a : Slot (J*b)) :=
  flip e (coeff (J*b) (sample J f) a.2.val a.1.val)

theorem num_le {M : ℕ} (e : Bool) (a : Slot M) : (num e a).natAbs ≤ M := by
  unfold num
  split <;> omega

theorem turn_flip {M : ℕ} (e : Bool) (a : Slot M) (x : ℝ) :
    flip e (turnZ (((a.1.val:ℝ)-a.2.val)*x)) = turnZ (num e a*x) := by
  cases e
  · simp [num,flip]
  · simp only [num,ite_true,flip,← turn_neg]
    congr 1
    push_cast
    ring

theorem twice {A : Type} [AddCommMonoid A] (m : ℕ) (f : ℕ → ℕ → A) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) = ∑ i ∈ range m, ∑ j ∈ range m, f i j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range m, f i j)]
  exact sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (fun j => f i j) m)

theorem unfold_soft (J b : ℕ) (f : ℕ → ℂ) (e : Bool) (x : ℝ) :
    flip e (soft J b f x) =
      ∑ a : Slot (J*b), value J b f e a * turnZ (num e a * (x/b)) := by
  rw [soft,formula,Fintype.sum_prod_type]
  simp_rw [value,← turn_flip,← map_mul,← map_sum]
  rw [twice (J*b) (fun i j => coeff (J*b) (sample J f) j i *
    turnZ (((i:ℝ)-j)*(x/b)))]

theorem value_mass {J b s : ℕ} (jp : 0<J) (bp : 0<b)
    (hs : J*b ≤ 2^s) {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (e : Bool) :
    ∑ a : Slot (J*b), ‖value J b f e a‖ ≤ b*(1280*((s:ℝ)+1)) := by
  rw [Fintype.sum_prod_type]
  simp only [value,flip_norm]
  rw [twice (J*b) (fun i j => ‖coeff (J*b) (sample J f) j i‖)]
  exact mass jp bp hs hf

end Niceness.Audit.Particle
