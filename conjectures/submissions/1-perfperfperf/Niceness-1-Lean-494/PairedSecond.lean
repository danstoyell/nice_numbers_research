import PairedCell

noncomputable section
namespace Niceness.Audit.Paired
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {Y K P R h : ℕ} {Z : ℕ → ℂ}

theorem corr_eq (hy : 0 < Y) (base : P = Y*K) (ξ : ℝ) (G : ℤ → ℂ) (hh : Y ∣ h) :
    corr (P*R) h (signal Y Z ξ G) =
      ∑ k ∈ range K, ∑ z ∈ range R, factorAB Y K Z ξ (fun _ => h) k z *
        ∑ y ∈ range Y, along P Y h G k y z := by
  rw [corr,base,complex_blocks,sum_comm (s:=range K)]
  apply sum_congr rfl
  intro z _
  rw [complex_blocks]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy'
  exact centered hy Z ξ G hh k y z (mem_range.mp hy')

theorem second (hy : 0 < Y) (base : P = Y*K) (ξ : ℝ) (G : ℤ → ℂ)
    (hh : Y ∣ h) (hz : ∀ i, ‖Z i‖ ≤ 1) :
    ‖corr (P*R) h (signal Y Z ξ G)‖^2 ≤
      2*(K:ℝ)*R*∑ v ∈ range Y, ∑ x ∈ range P, line P R h v x G := by
  have t := remove_weight (range K ×ˢ range R)
    (fun i => factorAB Y K Z ξ (fun _ => h) i.1 i.2)
    (fun i => ∑ y ∈ range Y, along P Y h G i.1 y i.2)
    (fun i _ => factor_capAB Z hz ξ _ i.1 i.2)
  rw [sum_product,sum_product,card_product,card_range,card_range,Nat.cast_mul] at t
  rw [corr_eq hy base ξ G hh]
  exact t.trans ((mul_le_mul_of_nonneg_left (along_bound P K R Y h base G)
    (by positivity)).trans_eq (by ring))

end Niceness.Audit.Paired
