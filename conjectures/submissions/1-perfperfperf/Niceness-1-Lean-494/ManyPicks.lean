import ManyLinear
import AuxShiftLaws

/-! # The progression picker uses uniform finite seeds -/
noncomputable section
namespace Niceness.Audit.Many
open Finset AuxNiceness.C3.Cost.Mid
open scoped BigOperators

variable {G : Type} {S : Finset G} {f : G → ℤ} {g : ℤ → G}

theorem picks_sample (hs : S.Nonempty) (h : ∀ i ∈ S, g (f i) = i) :
    Samples (picksAF S f g hs h) (fun u : S => f u) := by
  classical
  have hin : Set.InjOn f S := fun i hi j hj u => by rw [←h i hi,←h j hj,u]
  intro F
  simp only [LawAE.avg,picksAF,sum_image hin,Fintype.expect_eq_sum_div_card,
    Fintype.card_coe,div_eq_mul_inv,mul_comm _ (S.card:ℝ)⁻¹]
  simp only [one_mul,mul_assoc,←mul_sum]
  congr 1
  rw [←sum_attach]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [←sum_attach]
  rfl

end Niceness.Audit.Many
