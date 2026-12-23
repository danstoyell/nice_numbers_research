import IntegralPotential

/-!
# Successive extraction

Arbitrary powers, including zero, are extracted by ordinary Cauchy estimates
at a bounded cost independent of the size of individual coordinates. At a
singleton the exponential multiplier and the increase of the potential
cancel, leaving the factor exp(1/K - 1).
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real

variable {α τ : Type*}

def poly (D : Finset τ) (a : τ → ℂ) (e : τ → α → ℕ) (s : Finset α) (z : α → ℂ) : ℂ :=
  ∑ d ∈ D, a d * ∏ i ∈ s, z i ^ e d i

def coefficient (D : Finset τ) (a : τ → ℂ) (e : τ → α → ℕ) (s : Finset α)
    (ν : α → ℕ) : ℂ :=
  ∑ d ∈ D, a d * ∏ i ∈ s, if ν i = e d i then (1:ℂ) else 0

def singletons (s : Finset α) (ν : α → ℕ) : ℕ := (s.filter fun i => ν i = 1).card

def energy (U : Finset (α → ℂ)) (K l : ℝ) (s : Finset α) (z : α → ℂ) : ℝ :=
  potential U l (fun u => ∑ i ∈ s, price K l (z i) (u i))

def charge (K l : ℝ) (q : ℕ) : ℝ := if q = 1 then K⁻¹ - 1 else 1 / l

theorem price_le {K l : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ ≤ K) (u : ℂ) :
    price K l z u ≤ 1 := by
  have ha : gain z u ≤ (K+1)*‖u‖ := by
    have h := Complex.re_le_norm (z*u)
    rw [norm_mul] at h
    unfold gain
    linarith [mul_le_mul_of_nonneg_right hz (norm_nonneg u), norm_nonneg u]
  unfold price
  nlinarith [mul_le_mul_of_nonneg_left ha hl.le,
    sq_nonneg (l * (K+1) * ‖u‖ - 1), sq_nonneg (l * (K+1) * ‖u‖)]

theorem potential_le {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {l : ℝ}
    (hl : 0 < l) {s t : ι → ℝ} (h : ∀ i ∈ U, t i ≤ s i + 1) :
    potential U l t ≤ potential U l s + 1 / l := by
  have hs : 0 < ∑ i ∈ U, exp (s i) := sum_pos (fun _ _ => exp_pos _) hU
  have ht : 0 < ∑ i ∈ U, exp (t i) := sum_pos (fun _ _ => exp_pos _) hU
  have he : ∑ i ∈ U, exp (t i) ≤ (∑ i ∈ U, exp (s i)) * exp 1 := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => by rw [← exp_add]; exact exp_le_exp.mpr (h i hi)
  unfold potential
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hl.le
  simpa [log_mul hs.ne' (exp_pos _).ne'] using log_le_log ht he

theorem extract (D : Finset τ) (a : τ → ℂ) (e : τ → α → ℕ) (s : Finset α)
    (ν : α → ℕ) {U : Finset (α → ℂ)} (hU : U.Nonempty)
    {K l C : ℝ} (hK : 1 ≤ K) (hl : 0 < l) (hC : 0 ≤ C)
    (h : ∀ z : α → ℂ, (∀ i ∈ s, ‖z i‖ ≤ K) → ‖poly D a e s z‖ ≤ C * exp (energy U K l s z)) :
    ‖coefficient D a e s ν‖ ≤ C * exp (log U.card / l + ∑ i ∈ s, charge K l (ν i)) := by
  classical
  induction s using Finset.induction_on generalizing a C with
  | empty =>
    simpa [poly, coefficient, energy, potential, singletons] using h 0 (by simp)
  | @insert i s hi ih =>
    let a' := fun d => a d * (if ν i = e d i then (1:ℂ) else 0)
    let delta := charge K l (ν i)
    have heq : coefficient D a e (insert i s) ν = coefficient D a' e s ν := by
      simp [coefficient, prod_insert hi, a']
    have hcnt : ∑ j ∈ insert i s, charge K l (ν j) =
        delta + ∑ j ∈ s, charge K l (ν j) := sum_insert hi
    rw [heq, hcnt, ← add_assoc, add_right_comm, exp_add _ delta, ← mul_assoc,
        mul_right_comm C _ (exp delta)]
    apply ih a' (C := C * exp delta) (by positivity)
    intro z hz
    let b := fun d => a d * ∏ j ∈ s, z j ^ e d j
    let m := fun d => e d i
    have ht : poly D a' e s z = take D b m (ν i) := by
      unfold poly take a' b m
      exact sum_congr rfl (fun d _ => mul_right_comm _ _ _)
    have hb (w : ℂ) (hw : ‖w‖ = K) :
        ‖line D b m w‖ ≤ C * exp (potential U l (fun u =>
          (∑ j ∈ s, price K l (z j) (u j)) + price K l w (u i))) := by
      let y := Function.update z i w
      have hy (j) (hj : j ∈ s) : y j = z j :=
        Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
      have hyi : y i = w := Function.update_self _ _ _
      have hvalid : ∀ j ∈ insert i s, ‖y j‖ ≤ K := by
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact (congrArg norm hyi).le.trans hw.le
        · rw [hy _ hj]
          exact hz _ hj
      have hpoly : poly D a e (insert i s) y = line D b m w := by
        unfold poly line b m
        apply sum_congr rfl
        intro d _
        rw [prod_insert hi, hyi, prod_congr (s₂ := s) rfl
          (fun j hj => congrArg (fun t : ℂ => t ^ e d j) (hy j hj))]
        ring
      have henergy : energy U K l (insert i s) y = potential U l (fun u =>
          (∑ j ∈ s, price K l (z j) (u j)) + price K l w (u i)) := by
        unfold energy
        congr 1
        funext u
        rw [sum_insert hi, hyi, add_comm]
        congr 1
        exact sum_congr rfl fun j hj => by rw [hy j hj]
      rw [← hpoly, ← henergy]
      exact h y hvalid
    rw [ht]
    by_cases hν : ν i = 1
    · obtain ⟨F,hF⟩ := potential_step hl hU
        (fun u => ∑ j ∈ s, price K l (z j) (u j)) (fun u => u i) K
      rw [hν, show delta = K⁻¹ - 1 by simp [delta, charge, hν], mul_assoc, ← exp_add,
        add_comm (K⁻¹ - 1), ← add_sub_assoc]
      apply take_one_le _ _ _ (by linarith) hC F
      intro w hw
      refine (hb w hw).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
      simpa only [energy, gain, ← add_sub_assoc] using hF w hw.le
    · rw [show delta = 1/l by simp [delta, charge, hν], mul_assoc, ← exp_add, add_comm (1/l)]
      apply take_le _ _ _ hK (by positivity)
      intro w hw
      refine (hb w hw).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
      apply potential_le hU hl
      intro u _
      exact add_le_add le_rfl (price_le hl hw.le _)

end Niceness.Audit.Circle
