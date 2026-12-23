import BridgeIdentity

/-!
# Passing from unnormalized sparse estimates to the functional
The real kernel is the average of a complex projection and its reflection.
Both estimates follow from the same hypothesis, applied to the given
masks and their conjugates.
-/
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit Audit.Joint
open scoped ComplexConjugate

variable {p : Params} {ρ : ℝ} {b : ℕ} {F : Circle.Masks b} {T : Finset (Fin b)}

def BandInput (p : Params) (b : ℕ) (ρ : ℝ) : Prop :=
  ∀ m ∈ A b, ∀ f g : Masks,
    FewMasks b (len b (m^2)) ρ f → FewMasks b (len b (m^3)) ρ g →
    ‖∑ n ∈ Circle.band b (len b (m^2)),
      compareAt p b (len b (m^2)) (len b (m^3)) f g n‖ ≤ exp (-101*b)*(A b).card

theorem shifted_band (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hr : ∀ n ∈ A b, Room p b n) (h : BandInput p b ρ)
    (hu : ∀ i, Contour.Bounded (F i)) (ht : (T.card:ℝ) ≤ ρ*b)
    (hph : ∀ i ∉ T, Circle.Phased (F i)) (s : ℕ) :
    ‖∑ n ∈ Circle.band b s, (Contour.wordProduct F (Circle.sample b (word b 2 3 n)) -
      Circle.shiftedProjection p b n F)‖ ≤ exp (-101*b)*(A b).card := by
  rcases (Circle.band b s).eq_empty_or_nonempty with he|⟨m,hm⟩
  · rw [he,sum_empty,norm_zero]
    positivity
  obtain ⟨hma,hml,rfl⟩ := Circle.band_root hb hm
  obtain ⟨f,c,hc,hfew,hrep⟩ := normalize_words hb hu ht hph
  have h₂ : FewMasks b (len b (m^2)) ρ f := by
    rw [←skip_zero f]
    apply hfew
    unfold Circle.Valid at hml
    omega
  have h₃ := hfew _ _ hml.le
  let g := skip f (len b (m^2))
  have eq : (∑ n ∈ Circle.band b (len b (m^2)),
      (Contour.wordProduct F (Circle.sample b (word b 2 3 n)) - Circle.shiftedProjection p b n F)) =
      c * ∑ n ∈ Circle.band b (len b (m^2)),
        compareAt p b (len b (m^2)) (len b (m^3)) f g n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hna,hnl,hne⟩ := Circle.band_root hb hn
    exact compare_formula hf hb hnl (hr n hna) hrep hml hne
  rw [eq,norm_mul,hc,one_mul]
  exact h m hma f g h₂ h₃

theorem adjoint_phased (hph : ∀ i ∉ T, Circle.Phased (F i)) :
    ∀ i ∉ T, Circle.Phased (Circle.adjointMasks F i) := by
  intro i hi
  obtain ⟨ξ,β,hξ,hg⟩ := hph i hi
  refine ⟨conj ξ, -β, by rw [Complex.norm_conj,hξ],?_⟩
  intro d
  simp [Circle.adjointMasks,hg,← Complex.exp_conj,neg_mul]

theorem sparse_band (hf : b ∈ powTwoFamily) (hb : 2 ≤ b)
    (hr : ∀ n ∈ A b, Room p b n) (h : BandInput p b ρ)
    (hu : ∀ i, Contour.Bounded (F i)) (ht : (T.card:ℝ) ≤ ρ*b)
    (hph : ∀ i ∉ T, Circle.Phased (F i)) (s : ℕ) :
    ‖∑ n ∈ Circle.band b s, (Contour.wordProduct F (Circle.sample b (word b 2 3 n)) -
      Circle.projectedProduct p b n F)‖ ≤ exp (-101*b)*(A b).card := by
  let shift := fun G : Circle.Masks b => ∑ n ∈ Circle.band b s,
    (Contour.wordProduct G (Circle.sample b (word b 2 3 n)) - Circle.shiftedProjection p b n G)
  have h₁ : ‖shift F‖ ≤ exp (-101*b)*(A b).card :=
    shifted_band hf hb hr h hu ht hph s
  have h₂ : ‖conj (shift (Circle.adjointMasks F))‖ ≤ exp (-101*b)*(A b).card := by
    rw [Complex.norm_conj]
    exact shifted_band hf hb hr h (Circle.adjoint_bounded hu) ht (adjoint_phased hph) s
  have eq : 2 * (∑ n ∈ Circle.band b s, (Contour.wordProduct F (Circle.sample b (word b 2 3 n)) -
      Circle.projectedProduct p b n F)) = shift F + conj (shift (Circle.adjointMasks F)) := by
    unfold shift
    rw [mul_sum,map_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [map_sub,mul_sub,Circle.projection_split]
    simp only [Contour.wordProduct,Circle.adjointMasks,map_prod,starRingEnd_self_apply]
    ring
  have bound := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [←eq,norm_mul,Complex.norm_ofNat] at bound
  linarith

theorem sparse_of_bridge (h0 : 0 ≤ p.η) (h1 : p.η ≤ 1/20) (h : BridgeInput p ρ) :
    Circle.SparseEstimate p ρ := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max 2 N,?_⟩
  intro b hf hb F hu T ht hph
  obtain ⟨hb,hNb⟩ := max_le_iff.mp hb
  have hband := sparse_band hf hb (fun _ hn => has_room h0 h1 hf hn) (hN b hf hNb) hu ht hph
  have hsum := Circle.two_bands hf (fun n =>
    Contour.wordProduct F (Circle.sample b (word b 2 3 n)) -
    Circle.projectedProduct p b n F) hband
  change ‖((∑ n ∈ A b, Contour.wordProduct F (Circle.sample b (word b 2 3 n))) -
      ∑ n ∈ A b, Circle.projectedProduct p b n F) / ((A b).card:ℂ)‖ ≤ _
  rw [←sum_sub_distrib,norm_div,Complex.norm_natCast]
  by_cases hempty : (A b).card = 0
  · rw [hempty,Nat.cast_zero,div_zero]
    positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (A b).card)]
  apply hsum.trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 2 ≤ exp (b:ℝ) := by
    linarith [add_one_le_exp (b:ℝ),show (2:ℝ) ≤ b by exact_mod_cast hb]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
  rw [←exp_add]
  congr 1
  ring

#print axioms sparse_of_bridge
end Niceness.SparseWork
