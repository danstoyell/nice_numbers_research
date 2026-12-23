import LowSieve
import FiniteBound

/-!
# Exterior estimate from the high lists alone

The first comparison exposes the g high pairs and reduces the low depth
to 1152. The second exposes those 1152 low pairs, so a high-list estimate
is required only after deleting at most 2304 individual tokens from
the original inventory. The high estimate uses the actual integer
sieve directly and contains no low-list conditions.
-/
noncomputable section
namespace Niceness.Audit.Low
open Finset Completion C3 Exterior
variable {b g d T : ℕ}

def high (ν : Fin b → ℕ) (g : ℕ) : ℝ :=
  (∑ n ∈ A b, weight ν (heads b g n)) / mass (size ν) b (2*g)

/-- The remaining one-sided estimate, needed only for almost-full inventories. -/
def HighLaw (g T : ℕ) (t : Joint.Target b) : Prop :=
  ∀ μ : Fin b → ℕ, μ ≤ Joint.inventory b t → b ≤ size μ + 2*T →
    |high μ g - (A b).card| ≤ ((A b).card:ℝ)/20

def mixed (ν : Fin b → ℕ) (g d : ℕ) : ℝ :=
  independent ν g d / mass (size ν) b (2*g+2*d)

private theorem expose (ν : Fin b → ℕ) {w : List ℕ} {m : ℕ}
    (hw : ∀ i ∈ w, i < b) (hl : w.length = m)
    (S : Finset ℕ) (f : ℕ → List ℕ) (p : ℝ) (k : ℕ) :
    ((∑ x ∈ S, weight ν (w ++ f x)) / p) / mass (size ν) b (m+k) =
      (weight ν w / mass (size ν) b m) *
      (((∑ x ∈ S, weight (ν - counts b w) (f x)) / p) /
        mass (size (ν - counts b w)) b k) := by
  simp only [weight_append,← mul_sum]
  by_cases h : weight ν w = 0
  · simp [h]
  · rw [size_sub hw (fits h),hl,mass_add]
    ring

theorem expose_high (hb : 0 < b) (ν : Fin b → ℕ) (g d : ℕ) :
    mixed ν g d = ∑ n ∈ A b, (weight ν (heads b g n) / mass (size ν) b (2*g)) *
      normalized (ν - counts b (heads b g n)) d := by
  rw [mixed,independent,sum_div]
  exact sum_congr rfl fun n _ =>
    expose ν (paired_valid hb g (headPair b g n)) (pair_len _ _ _) _ (lowWord b d) _ _

theorem expose_low (hb : 0 < b) (ν : Fin b → ℕ) (g d : ℕ) :
    mixed ν g d = (∑ x ∈ range (b^d), (weight ν (lowWord b d x) / mass (size ν) b (2*d)) *
      high (ν - counts b (lowWord b d x)) g) / (b:ℝ)^d := by
  rw [mixed,independent,← sum_div,sum_comm,div_right_comm,add_comm (2*g),sum_div
    (s := range (b^d))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have he := expose ν (paired_valid hb d (x^2,x^3)) (pair_len _ _ _) (A b)
    (heads b g) 1 (2*g)
  rw [div_one,div_one] at he
  refine Eq.trans ?_ he
  congr 1
  exact sum_congr rfl fun n _ => weight_perm ν List.perm_append_comm

theorem high_first {ν : Fin b → ℕ} (hν : D ν ≤ 4) (hsize : size ν = b)
    {s : ℕ} (hs : 8192 ≤ s) (he : b = 2^s) (hcut : 1152 ≤ T) (hT : T ≤ g)
    (hr : 8*g ≤ b) :
    |mixed ν g g - mixed ν g T| ≤ high ν g * (1/(b:ℝ)^2) := by
  have hb : 0 < b := by rw [he]; positivity
  rw [expose_high hb,expose_high hb,← sum_sub_distrib,high,sum_div,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n _
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ weight ν (heads b g n) /
    mass (size ν) b (2*g) by unfold weight mass; positivity)]
  by_cases h : weight ν (heads b g n) = 0
  · simp [h]
  have hw : ∀ i ∈ heads b g n, i < b := paired_valid hb _ _
  have hμ : size (ν - counts b (heads b g n)) = b - 2*g := by
    rw [size_sub hw (fits h),hsize,heads,pair_len]
  have hD : D (ν - counts b (heads b g n)) ≤ 4 :=
    (D_mono (tsub_le_self : ν - counts b (heads b g n) ≤ ν)).trans hν
  exact mul_le_mul_of_nonneg_left (transfer hD (by omega) hs he hcut hT (by omega))
    (by unfold weight mass; positivity)

theorem low_first (hb : 0 < b) (heven : Even b) {t : Joint.Target b}
    (h : HighLaw g T t) :
    |mixed (Joint.inventory b t) g T - normalized (Joint.inventory b t) T * (A b).card| ≤
      normalized (Joint.inventory b t) T * (((A b).card:ℝ)/20) := by
  let ν := Joint.inventory b t
  let u := fun x => weight ν (lowWord b T x) / mass (size ν) b (2*T)
  let H := fun x => high (ν - counts b (lowWord b T x)) g
  have hn : normalized ν T = (∑ x ∈ range (b^T), u x)/(b:ℝ)^T := by
    unfold normalized mean u
    rw [← sum_div,div_right_comm]
  have hμ (x : ℕ) : |u x * H x - u x * (A b).card| ≤ u x * (((A b).card:ℝ)/20) := by
    have hu : 0 ≤ u x := by unfold u weight mass; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hu]
    by_cases hz : weight ν (lowWord b T x) = 0
    · simp [u,hz]
    have hw : ∀ i ∈ lowWord b T x, i < b := paired_valid hb _ _
    have hsize : size (ν - counts b (lowWord b T x)) = b - 2*T := by
      rw [size_sub hw (fits hz),show size ν = b from Joint.inventory_sum heven t,lowWord,pair_len]
    exact mul_le_mul_of_nonneg_left (h _ (tsub_le_self) (by omega)) hu
  rw [expose_low hb,hn,div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (b:ℝ)^T),sum_mul,sum_mul,← sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ => hμ x))) (by positivity)

/-- The independent exterior has relative error less than one tenth. -/
theorem independent_bound {s : ℕ} (hs : 8192 ≤ s) (he : b = 2^s)
    (hcut : 1152 ≤ g) (hr : 8*g ≤ b) {t : Joint.Target b} (h : HighLaw g 1152 t) :
    |mixed (Joint.inventory b t) g g - (A b).card| ≤ ((A b).card:ℝ)/10 := by
  let ν := Joint.inventory b t
  let a : ℝ := (A b).card
  have hb : 512 ≤ b := by have hh := Nat.lt_two_pow_self (n := s); omega
  have heven : Even b := by rw [he]; exact even_two.pow_of_ne_zero (by omega)
  have hsize : size ν = b := Joint.inventory_sum heven t
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hT : 1000*(2*1152+10)^2 ≤ 2^(s/3) :=
    (by decide : 1000*(2*1152+10)^2 ≤ 2^40).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : |normalized ν 1152 - 1| ≤ 1/100 := inventory_start (by omega) he hT t
  have hh : |high ν g - a| ≤ a/20 := h ν le_rfl (by omega)
  have hh' : high ν g ≤ 2*a := by linarith [(abs_le.mp hh).2]
  have hl' : normalized ν 1152 ≤ 11/10 := by linarith [(abs_le.mp hl).2]
  have h₁ : |mixed ν g g - mixed ν g 1152| ≤ 2*a*(1/1000) := by
    refine (high_first (inventory_bound t) hsize hs he le_rfl hcut hr).trans ?_
    have hbr : (512:ℝ) ≤ b := by exact_mod_cast hb
    exact mul_le_mul hh' (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hbr]))
      (by positivity) (by positivity)
  have h₂ : |mixed ν g 1152 - normalized ν 1152 * a| ≤ (11/10)*(a/20) :=
    (low_first (by omega) heven h).trans (mul_le_mul_of_nonneg_right hl' (by positivity))
  have h₃ : |normalized ν 1152 * a - a| ≤ (1/100)*a := by
    rw [← sub_one_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right hl ha
  change |mixed ν g g - a| ≤ a/10
  exact (abs_sub_le _ (mixed ν g 1152) _).trans
    ((add_le_add h₁ ((abs_sub_le _ (normalized ν 1152 * a) _).trans
      (add_le_add h₂ h₃))).trans (by linarith))

/-- Exactly the exterior field of Joint.Bounds, now conditional only on
the high-list law for almost-full inventories. -/
theorem exterior {p : Joint.Params} (h₀ : 0 ≤ p.η) (h₁ : p.η ≤ 1/20)
    (hf : b ∈ powTwoFamily) {s : ℕ} (hs : 8192 ≤ s) (he : b = 2^s)
    (hcut : 1152 ≤ Joint.guard p b) {t : Joint.Target b}
    (h : HighLaw (Joint.guard p b) 1152 t) :
    5 * |(∑ n ∈ A b, Joint.assignments p b n t) -
      Joint.expectedInjections b (Joint.exteriorSize p b)| ≤
      Joint.expectedInjections b (Joint.exteriorSize p b) := by
  let g := Joint.guard p b
  let ν := Joint.inventory b t
  have hb : 512 ≤ b := by have hh := Nat.lt_two_pow_self (n := s); omega
  have hr : 8*g ≤ b := (guard_room h₀ h₁ hb).1
  have heven : Even b := by rw [he]; exact even_two.pow_of_ne_zero (by omega)
  have hsize : size ν = b := Joint.inventory_sum heven t
  have hm : 0 < mass b b (4*g) := mass_pos (by omega) (by omega)
  have hi := independent_bound hs he hcut hr h
  have heq : independent ν g g = mixed ν g g * mass b b (4*g) := by
    rw [mixed,hsize,show 2*g+2*g=4*g by omega,div_mul_cancel₀ _ hm.ne']
  have hr' : Joint.expectedInjections b (Joint.exteriorSize p b) =
      (A b).card * mass b b (4*g) := rfl
  have hpred : 0 ≤ Joint.expectedInjections b (Joint.exteriorSize p b) := by rw [hr']; positivity
  have hdiff : |independent ν g g - Joint.expectedInjections b (Joint.exteriorSize p b)| ≤
      Joint.expectedInjections b (Joint.exteriorSize p b) / 10 := by
    rw [heq,hr',← sub_mul,abs_mul,abs_of_pos hm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hi hm.le
  have htot := (abs_sub_le _ (independent ν g g) _).trans
    (add_le_add (decouple_relative h₀ h₁ hf hb t) hdiff)
  linarith

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.exterior
