import ParticlePrice

noncomputable section
namespace Niceness.Audit.Particle
open Finset Real Progression AuxNiceness.C3.Cost.Mid
open scoped Classical
variable {I : Type} [Fintype I] {b U R P s n H K : ℕ}

theorem count_modes (J : ℕ) : (modes J).card ≤ 2*J := by
  apply (card_erase_le (a:=0) (s:=Ioc (-(J:ℤ)) (J:ℤ))).trans
  rw [Int.card_Ioc]
  omega

theorem budget (P : ℕ) (hk : 1000 ≤ K) :
    (2:ℝ)*K^4*(K*(P/(K:ℝ)^32)+P/(K:ℝ)^16) ≤ P*(1/(K:ℝ)^8) := by
  have kp : 0<K := by omega
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast kp
  have k4 : (4:ℝ) ≤ (K:ℝ)^4 :=
    le_trans (by exact_mod_cast (show 4 ≤ K by omega)) (le_self_pow₀ k1 (by decide))
  have lo : (K:ℝ)*(P/(K:ℝ)^32) ≤ P/(K:ℝ)^16 := by
    apply le_trans (b:=(P:ℝ)/(K:ℝ)^31)
    · exact le_of_eq (by field_simp)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ k1 (by decide))
  apply (mul_le_mul_of_nonneg_left (add_le_add lo le_rfl) (by positivity)).trans
  calc
    _ = 4*((P:ℝ)/(K:ℝ)^12) := by field_simp;ring
    _ ≤ (K:ℝ)^4*(P/(K:ℝ)^12) := by gcongr
    _ = _ := by field_simp

theorem total_bound (hk : 1000 ≤ K) (bp : 0<b) (bu : b ≤ U)
    (hm : 2^n*Fintype.card I ≤ K) (hn : 2^n ≤ K) (hr : 0<R)
    (hu : K^20 ≤ U) (hh : K^20*H ≤ R) {S : Finset ℕ} (hs : S.card ≤ P)
    {X : ℕ → I → ℤ → ℝ} (hc : Edges U R P S X) {f : I → ℕ → ℂ}
    (hf : ∀ i j, ‖f i j‖ ≤ 1) (α : ℕ → ℝ) (ps : ℕ → List LawAE)
    (hl : ∀ x ∈ S, (ps x).length = n) (he : ∀ x ∈ S, Steps H (ps x))
    (smooth : ∀ a : ℤ, a ≠ 0 → a.natAbs ≤ K^4 →
      ∑ x ∈ S, sparse R (α x) a (ps x) (smoothGroup (U^4) b f (X x)) ≤
        K*(P/(K:ℝ)^32)) :
    ∑ x ∈ S, total R (K^4) (α x) (ps x) (rawGroup b f (X x)) ≤ P*(1/(K:ℝ)^8) := by
  unfold total
  rw [sum_comm]
  apply le_trans _ (budget P hk)
  apply le_trans (b:=∑ _a ∈ modes (K^4), (K*(P/(K:ℝ)^32)+P/(K:ℝ)^16))
  · apply sum_le_sum
    intro a ha
    obtain ⟨hz,h⟩ := mem_erase.mp ha
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
    have h₃ : a.natAbs ≤ K^4 := by omega
    exact (transfer bp bu hf hs hc α ps hl he a (smooth a hz h₃)).trans
      (add_le_add le_rfl (loss_cost hk hm hn hr hu hh P))
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast count_modes (K^4)

end Niceness.Audit.Particle
