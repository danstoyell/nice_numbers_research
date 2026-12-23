import LowMix
import LowTokens

/-!
# Weighted transfer to fixed depth for the low lists

All expectations are over the actual root residue modulo b^d. The result
is uniform in subinventories, with the full sign and normalization losses
already charged. The only assumptions on the tokens are the bound on
the factorial product and the number of free tokens.
-/
noncomputable section
namespace Niceness.Audit.Low
open Finset Completion C3 Exterior
variable {b : ℕ}

theorem paired_valid (hb : 0 < b) (d : ℕ) (x : ℕ × ℕ) :
    ∀ i ∈ paired b d x, i < b := by
  intro i hi
  rcases List.mem_append.mp hi with h|h
  all_goals
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ hb

private theorem append_valid {u v : List ℕ} (hu : ∀ i ∈ u, i < b) (hv : ∀ i ∈ v, i < b) :
    ∀ i ∈ u ++ v, i < b := by
  intro i hi
  exact (List.mem_append.mp hi).elim (hu i) (hv i)

def signedTest (ν : Fin b → ℕ) (P : Finset (Tokens ν)) (w : List ℕ) :=
  weight (portion ν P) w / 4

theorem signed_bounded {ν : Fin b → ℕ} (hν : D ν ≤ 4) (P : Finset (Tokens ν)) :
    Bounded (signedTest ν P) := by
  intro w
  obtain ⟨hn,hh⟩ := weight_bounds ((D_mono (portion_le ν P)).trans hν) w
  unfold signedTest
  constructor <;> linarith

def scale (ν : Fin b → ℕ) (d : ℕ) : ℝ :=
  (Fintype.card (Finset (Tokens ν)) : ℝ) / (4^d * 16)

theorem sign_scale (ν : Fin b → ℕ) (d : ℕ) {u v : List ℕ}
    (hu : ∀ i ∈ u, i < b) (hv : ∀ i ∈ v, i < b)
    (hl : u.length + v.length = 2*d) :
    (∑ P : Finset (Tokens ν), signedTest ν P u * signedTest ν Pᶜ v) =
      scale ν d * weight ν (u++v) := by
  have h := sign_identity ν hu hv
  rw [hl,pow_mul, show (2:ℝ)^2 = 4 by norm_num, div_eq_iff (by positivity)] at h
  unfold signedTest scale
  simp only [div_mul_div_comm, ← sum_div, h]
  ring

theorem sign_refresh (ν : Fin b → ℕ) (j : ℕ) {u v : List ℕ}
    (hu : ∀ i ∈ u, i < b) (hv : ∀ i ∈ v, i < b)
    (hl : u.length + v.length = 2*j) :
    (∑ P : Finset (Tokens ν), signedTest ν P u * refresh b (signedTest ν Pᶜ) v) =
      scale ν (j+1) * (weight ν (u++v) * mass (size ν-2*j) b 2) := by
  unfold refresh
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  have hh : ∀ i ∈ range b, ∀ z ∈ range b,
      (∑ P : Finset (Tokens ν), signedTest ν P u * signedTest ν Pᶜ (v ++ [i,z])) =
        scale ν (j+1) * weight ν ((u++v)++[i,z]) := by
    intro i hi z hz
    have hw : ∀ a ∈ [i,z], a < b := by
      simpa using And.intro (mem_range.mp hi) (mem_range.mp hz)
    rw [List.append_assoc]
    apply sign_scale ν _ hu (append_valid hv hw)
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [sum_comm]
  have hp : (∑ i ∈ range b, ∑ P : Finset (Tokens ν), ∑ z ∈ range b,
      signedTest ν P u * signedTest ν Pᶜ (v ++ [i,z])) =
      scale ν (j+1) * ∑ i ∈ range b, ∑ z ∈ range b, weight ν ((u++v)++[i,z]) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm,mul_sum]
    exact sum_congr rfl (hh i hi)
  rw [hp, add_pair ν _ (append_valid hu hv), List.length_append,hl,mass]
  ring

theorem sign_error (hb : 0 < b) (ν : Fin b → ℕ) (r k n : ℕ) :
    (∑ P : Finset (Tokens ν), error b r k (signedTest ν P) (signedTest ν Pᶜ) n) =
      scale ν (r+k+1) * (weight ν (lowWord b (r+k+1) n) -
        weight ν (lowWord b (r+k) n) * mass (size ν-2*(r+k)) b 2) := by
  let u := lowWord b r n
  let v := lowKeep b r k 1 n
  let w := lowFree b r k 1 n
  have hu : ∀ i ∈ u, i < b := paired_valid hb _ _
  have hv : ∀ i ∈ v, i < b := paired_valid hb _ _
  have hw : ∀ i ∈ w, i < b := paired_valid hb _ _
  have hl : u.length + v.length = 2*(r+k) := by
    simp only [u,v,lowWord,lowKeep,pair_len,mul_add]
  have hh : u.length + (v++w).length = 2*(r+k+1) := by
    have h : w.length = 2 := pair_len _ _ _
    rw [List.length_append,h]
    omega
  have h₁ := sign_scale ν (r+k+1) hu (append_valid hv hw) hh
  have h₂ := sign_refresh ν (r+k) hu hv hl
  have h₃ := low_layout hb r k 1 n
  unfold u v w at h₁
  unfold u v at h₂
  simp only [error,mul_sub,sum_sub_distrib,h₁,h₂,
    weight_perm ν h₃.1,weight_perm ν h₃.2,List.append_assoc]
  
/-- Mean number of compatible injections, with one uniform low residue. -/
def mean (ν : Fin b → ℕ) (d : ℕ) : ℝ :=
  (∑ n ∈ range (b^d), weight ν (lowWord b d n)) / (b:ℝ)^d

def normalized (ν : Fin b → ℕ) (d : ℕ) : ℝ :=
  mean ν d / mass (size ν) b (2*d)

theorem repeat_mean (hb : 0 < b) (ν : Fin b → ℕ) (d t : ℕ) :
    (∑ n ∈ range (b^(d+t)), weight ν (lowWord b d n)) / (b:ℝ)^(d+t) = mean ν d := by
  rw [pow_add, real_blocks]
  simp only [periodic hb, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, pow_add, mean]
  rw [mul_comm ((b:ℝ)^d),mul_div_mul_left _ _ (by positivity)]

theorem error_sum (hb : 0 < b) (ν : Fin b → ℕ) (r k : ℕ) :
    (∑ P : Finset (Tokens ν), (∑ n ∈ range (b^(r+k+1)),
      error b r k (signedTest ν P) (signedTest ν Pᶜ) n) / (b:ℝ)^(r+k+1)) =
      scale ν (r+k+1) * (mean ν (r+k+1) -
        mean ν (r+k) * mass (size ν-2*(r+k)) b 2) := by
  rw [← sum_div, sum_comm]
  simp only [sign_error hb, ← mul_sum, sum_sub_distrib, ← sum_mul]
  rw [mul_div_assoc, sub_div, mul_div_right_comm, repeat_mean hb]
  rfl

theorem block_step {ν : Fin b → ℕ} (hν : D ν ≤ 4)
    {s r k u : ℕ} (hs : 8192 ≤ s) (he : b=2^s)
    (hu : 12 ≤ u) (hr : 80*u ≤ r) (hr' : r+16*u ≤ 192*u) (hk : k+1=16*u)
    (room : b + 4*(r+k+1) ≤ 2*size ν) :
    |normalized ν (r+k+1) - normalized ν (r+k)| ≤ 1/(b:ℝ)^3 := by
  have hb : 0 < b := by rw [he]; positivity
  let d := r+k+1
  let δ := (1/(b:ℝ)^3)/(16*16^d)
  have hh (P : Finset (Tokens ν)) :
      |(∑ n ∈ range (b^d), error b r k (signedTest ν P) (signedTest ν Pᶜ) n) /
        (b:ℝ)^d| ≤ δ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (b:ℝ)^d)]
    exact (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact block_mix hs he hu hr hr' hk (signed_bounded hν P) (signed_bounded hν Pᶜ))
  let S := fun P : Finset (Tokens ν) => (∑ n ∈ range (b^d),
    error b r k (signedTest ν P) (signedTest ν Pᶜ) n) / (b:ℝ)^d
  have hsum : |∑ P, S P| ≤ (Fintype.card (Finset (Tokens ν)) : ℝ) * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun P _ => hh P))
  have hscale : 0 < scale ν d := by unfold scale; positivity
  have hraw : |mean ν d - mean ν (r+k) * mass (size ν-2*(r+k)) b 2| ≤ (4:ℝ)^d * 16 * δ := by
    apply (mul_le_mul_iff_right₀ hscale).mp
    unfold S d at hsum
    rw [error_sum hb,abs_mul,abs_of_pos hscale] at hsum
    refine hsum.trans_eq ?_
    unfold scale
    field_simp
  have hlen : 2*(r+k)+2 = 2*d := by omega
  have h := ratio_step (s := size ν) (k := 2*(r+k)) (t := 2)
    (p := mean ν d) (q := mean ν (r+k)) (δ := δ) hb (by omega)
    (by rw [hlen,pow_mul]; norm_num; exact hraw)
  rw [hlen,pow_mul,show (4:ℝ)^2 = 16 by norm_num] at h
  exact h.trans_eq (mul_div_cancel₀ _ (by positivity))

theorem adjacent {ν : Fin b → ℕ} (hν : D ν ≤ 4)
    {s j : ℕ} (hs : 8192 ≤ s) (he : b=2^s) (hj : 1152 ≤ j+1)
    (room : b + 4*(j+1) ≤ 2*size ν) :
    |normalized ν (j+1) - normalized ν j| ≤ 1/(b:ℝ)^3 := by
  let u := (j+1)/96
  let k := 16*u-1
  let r := j-k
  have h₀ : 12 ≤ u := by unfold u; omega
  have h₁ : r+k=j := by unfold r k u; omega
  have h₂ : k+1=16*u := by unfold k; omega
  have h₃ : 80*u ≤ r := by unfold r k u; omega
  have h₄ : r+16*u ≤ 192*u := by unfold r k u; omega
  rw [← h₁] at room ⊢
  exact block_step hν hs he h₀ h₃ h₄ h₂ room

/-- Section 13, comparison (2) for the low lists, with no mixing assumptions. -/
theorem transfer {ν : Fin b → ℕ} (hν : D ν ≤ 4) (hsize : size ν ≤ b)
    {s T d : ℕ} (hs : 8192 ≤ s) (he : b=2^s) (hT : 1152 ≤ T) (ht : T ≤ d)
    (room : b + 4*d ≤ 2*size ν) :
    |normalized ν d - normalized ν T| ≤ 1/(b:ℝ)^2 := by
  have hb : 0 < b := by rw [he]; positivity
  refine (iterate_steps (normalized ν) (fun _ => 1/(b:ℝ)^3) T
    (fun _ => by positivity) d ht ?_).trans ?_
  · intro i hi hid
    cases i with
    | zero => omega
    | succ j => exact ⟨j,by omega,by omega,adjacent hν hs he (by omega) (by omega)⟩
  · rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (show d-T ≤ b by omega)) (by positivity : 0 ≤ 1/(b:ℝ)^3)).trans
    exact le_of_eq (by field_simp)

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.transfer
