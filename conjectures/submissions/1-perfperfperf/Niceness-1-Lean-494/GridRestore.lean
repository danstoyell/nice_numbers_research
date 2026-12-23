import GridGram
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint

variable {p : Params} {b U V : ℕ} {x : ℝ}

def loss (Q U V : ℕ) : ℝ := ((Q:ℝ)+1)^2 * (16*(Q/U:ℝ)+(Q:ℝ)^2/V)

theorem restore (hf : b ∈ powTwoFamily) (hv : 0 < V) (hx : NearGrid p b U V x)
    (f : ℕ → ℂ) (hc : ∀ i < V, ‖f i‖ ≤ 1) :
    ‖probe V f x - ∑ u ∈ spectrum p b, probe V f u * echo V u x‖ ≤
      loss (height p b) U V := by
  obtain ⟨θ,hθ,z,he⟩ := hx
  let e : ℝ := (height p b:ℝ)/U
  let d : ℝ := (height p b:ℝ)^2/V
  have he' : 0 ≤ e := by unfold e; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have herr (u : ℝ) : ‖echo V u x - echo V u θ‖ ≤ 8*e :=
    probe_diff z hv he (fun _ _ => (wave_norm _).le)
  have hbound (u : ℝ) (hu : u ∈ spectrum p b) :
      ‖(if u = θ then probe V f x else 0) - probe V f u * echo V u x‖ ≤ 16*e+d := by
    by_cases h : u = θ
    · subst u
      rw [ite_eq_left rfl]
      have h1 := probe_diff z hv he hc
      have h2 := herr θ
      rw [echo_diag hv, norm_sub_rev] at h2
      have h3 : ‖probe V f θ - probe V f θ * echo V θ x‖ ≤ 8*e := by
        rw [show probe V f θ - probe V f θ * echo V θ x =
          probe V f θ * (1 - echo V θ x) by ring,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (probe_unit hv hc _)).trans h2
      apply (norm_sub_le_norm_sub_add_norm_sub _ (probe V f θ) _).trans
      change ‖probe V f x - probe V f θ‖ ≤ 8*e at h1
      linarith
    · rw [ite_eq_right h,zero_sub,norm_neg,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (probe_unit hv hc u)).trans
      have hu' : ‖echo V u θ‖ ≤ d := echo_off hf hu hθ h
      linarith [herr u, norm_le_norm_sub_add (echo V u x) (echo V u θ)]
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hbound)
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left hθ,sum_const,nsmul_eq_mul] at hsum
  apply hsum.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast spectrum_size p b)
    (by positivity : 0 ≤ 16*e+d)

end Niceness.SparseWork
