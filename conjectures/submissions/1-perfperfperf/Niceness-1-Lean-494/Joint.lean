import Ratio

/-!
Two simultaneous digit replacements for all the bases in conjecture 1.
The coefficients below use unnormalized sums and a real cosine kernel.
Discrepancy and MainEvaluation are propositions, not imported facts.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Real Finset MvPolynomial
open Filter
open scoped Topology

abbrev Target (b : ℕ) := Option {p : ℕ × ℕ // p ∈ swaps b}

def test (b : ℕ) (t : Target b) (w : List ℕ) : ℝ :=
  match t with
  | none => if Pandigital b w then 1 else 0
  | some p => if HasProfile b p.val.1 p.val.2 w then 4 else 0

def observed (b : ℕ) (t : Target b) : ℝ :=
  ∑ n ∈ A b, test b t (word b 2 3 n)

theorem observed_ordinary {b : ℕ} (hb : 2 ≤ b) :
    observed b none = ((niceList b).length : ℝ) := by
  have heq : (A b).filter (Nice b) = (I b).filter (Nice b) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩,
      fun h => ⟨h.2.mem_A hb, h.2⟩⟩
  change (∑ n ∈ A b, if Nice b n then (1:ℝ) else 0) = _
  rw [← sum_filter, heq, sum_const, nsmul_eq_mul, mul_one, niceList, length_sort]

theorem observed_swap {b : ℕ} (p : ℕ × ℕ) (hp : p ∈ swaps b) :
    observed b (some ⟨p,hp⟩) = 4 * (profileCount b p.1 p.2 : ℝ) := by
  change (∑ n ∈ A b, if HasProfile b p.1 p.2 (word b 2 3 n) then (4:ℝ) else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

def histogram : List ℕ → (ℕ →₀ ℕ)
  | [] => 0
  | d :: ds => histogram ds + Finsupp.single d 1

theorem hist_count (w : List ℕ) (d : ℕ) : histogram w d = w.count d := by
  induction w with
  | nil => simp [histogram]
  | cons a l ih => simp [histogram, Finsupp.single_apply, List.count_cons, ih]

theorem hist_perm (w v : List ℕ) : histogram w = histogram v ↔ w.Perm v := by
  rw [List.perm_iff_count]
  simp only [← hist_count]
  exact ⟨fun h d => by rw [h], fun h => Finsupp.ext h⟩

def digitProduct (w : List ℕ) : MvPolynomial ℕ ℝ := (w.map X).prod

theorem digitProduct_eq (w : List ℕ) : digitProduct w = monomial (histogram w) 1 := by
  induction w with
  | nil => simp [digitProduct, histogram, monomial_zero']
  | cons a l ih =>
    change X a * digitProduct l = _
    rw [ih, histogram, monomial_add_single, pow_one, mul_comm]

def qty (i j d : ℕ) : ℕ :=
  if d % 2 = 0 then (if d / 2 = i then 2 else if d / 2 = j then 0 else 1)
  else (if d / 2 = j then 2 else if d / 2 = i then 0 else 1)

def swapIndex (b i j : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range b) (fun d => if d < b then qty i j d else 0)
    (by intro d hd; simp only [mem_range]; by_contra h; simp [h] at hd)

theorem hist_swap {b : ℕ} (he : Even b) (i j : ℕ) (w : List ℕ)
    (hw : ∀ d ∈ w, d < b) :
    histogram w = swapIndex b i j ↔ HasProfile b i j w := by
  have hq (d : ℕ) : swapIndex b i j d = if d < b then qty i j d else 0 := rfl
  obtain ⟨l,hl⟩ := he
  constructor
  · intro h k hk
    rw [← hist_count, ← hist_count, h, hq, hq, ite_eq_left (show 2*k < b by omega),
      ite_eq_left (show 2*k+1 < b by omega)]
    simp [qty, show (2*k+1) / 2 = k by omega]
  · intro h
    ext d
    rw [hist_count, hq]
    split_ifs with hd
    · obtain ⟨h1,h2⟩ := h (d/2) (by omega)
      unfold qty
      split
      · rwa [show 2*(d/2) = d by omega] at h1
      · rwa [show 2*(d/2)+1 = d by omega] at h2
    · exact List.count_eq_zero_of_not_mem (fun hm => hd (hw d hm))

def index (b : ℕ) (t : Target b) : ℕ →₀ ℕ :=
  match t with
  | none => histogram (List.range b)
  | some u => swapIndex b u.val.1 u.val.2

def factor {b : ℕ} (t : Target b) : ℝ :=
  match t with
  | none => 1
  | some _ => 4

theorem extract {b : ℕ} (he : Even b) (t : Target b) (w : List ℕ)
    (hw : ∀ d ∈ w, d < b) :
    factor t * (digitProduct w).coeff (index b t) = test b t w := by
  rw [digitProduct_eq, coeff_monomial]
  cases t with
  | none =>
    simp only [factor, index, hist_perm, one_mul, test, Pandigital]
    rfl
  | some u =>
    simp only [factor, index, hist_swap he _ _ w hw, test]
    split_ifs <;> simp_all

def actual (b : ℕ) : MvPolynomial ℕ ℝ :=
  ∑ n ∈ A b, digitProduct (word b 2 3 n)

theorem actual_extract (b : ℕ) (t : Target b) (hb : 2 ≤ b) (he : Even b) :
    factor t * (actual b).coeff (index b t) = observed b t := by
  rw [actual, coeff_sum, mul_sum, observed]
  refine sum_congr rfl fun n _ => extract he t _ ?_
  intro d hd
  rcases List.mem_append.mp hd with h|h <;> exact Nat.digits_lt_base hb h
structure Params where
  C₀ : ℝ
  η : ℝ

def guard (p : Params) (b : ℕ) := ⌊3*p.η*(rootLen b : ℝ)⌋₊
def width (p : Params) (b n j : ℕ) := len b (n^j) - 2*guard p b
def height (p : Params) (b : ℕ) := ⌊exp (p.C₀ * (b : ℝ))⌋₊
def fractions (p : Params) (b : ℕ) : Finset (ℕ × ℕ) :=
  ((range (height p b + 1)) ×ˢ (range (height p b + 1))).filter
    fun u => u.1 < u.2 ∧ Nat.Coprime u.1 u.2 ∧ u.2 % 2 = 1

def core (p : Params) (b n j : ℕ) : ℕ :=
  n^j / b^(guard p b) % b^(width p b n j)

def splice (p : Params) (b n j y : ℕ) : List ℕ :=
  let w := Nat.digits b (n^j)
  w.take (guard p b) ++ lowDigits b y (width p b n j) ++ w.drop (guard p b + width p b n j)

def strings (p : Params) (b n : ℕ) :=
  range (b^(width p b n 2)) ×ˢ range (b^(width p b n 3))

def rewritten (p : Params) (b n : ℕ) (z : ℕ × ℕ) :=
  splice p b n 2 z.1 ++ splice p b n 3 z.2

def freq (u : ℕ × ℕ) := (u.1 : ℝ) / u.2

def kernel (p : Params) (b n : ℕ) (y z : ℕ × ℕ) : ℝ :=
  (∑ u ∈ fractions p b, ∑ v ∈ fractions p b,
    cos (2*π*(freq u * ((y.1:ℝ)-z.1) + freq v * ((y.2:ℝ)-z.2)))) /
      (b:ℝ)^(width p b n 2 + width p b n 3)

theorem kernel_symm (p : Params) (b n : ℕ) (y z : ℕ × ℕ) :
    kernel p b n y z = kernel p b n z y := by
  unfold kernel
  apply congrArg (fun x : ℝ => x / (b:ℝ)^(width p b n 2 + width p b n 3))
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [← cos_neg]
  apply congrArg Real.cos
  ring

def weight (p : Params) (b n : ℕ) :=
  kernel p b n (core p b n 2, core p b n 3)

def projected (p : Params) (b : ℕ) : MvPolynomial ℕ ℝ :=
  ∑ n ∈ A b, ∑ z ∈ strings p b n,
    weight p b n z • digitProduct (rewritten p b n z)


theorem splice_valid (p : Params) {b : ℕ} (hb : 2 ≤ b) (n j y : ℕ) :
    ∀ d ∈ splice p b n j y, d < b := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · rcases List.mem_append.mp h with hl|hl
    · exact Nat.digits_lt_base hb (List.mem_of_mem_take hl)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
      exact Nat.mod_lt _ (by omega)
  · exact Nat.digits_lt_base hb (List.mem_of_mem_drop h)

def localValue (p : Params) (b n : ℕ) (t : Target b) : ℝ :=
  ∑ z ∈ strings p b n, weight p b n z * test b t (rewritten p b n z)

def value (p : Params) (b : ℕ) (t : Target b) : ℝ :=
  ∑ n ∈ A b, localValue p b n t

theorem projected_extract (p : Params) (b : ℕ) (t : Target b) (hb : 2 ≤ b) (he : Even b) :
    factor t * (projected p b).coeff (index b t) = value p b t := by
  simp only [projected, coeff_sum, coeff_smul, smul_eq_mul, value, localValue, mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun z _ => ?_
  rw [mul_left_comm, extract he]
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact splice_valid p hb n 2 z.1 d h
  · exact splice_valid p hb n 3 z.2 d h

theorem discrepancy_eq (p : Params) (b : ℕ) (t : Target b) (hb : 2 ≤ b) (he : Even b) :
    factor t * (actual b - projected p b).coeff (index b t) =
      observed b t - value p b t := by
  rw [coeff_sub, mul_sub, actual_extract _ _ hb he, projected_extract _ _ _ hb he]

/-- Analytic hypothesis from Sections 2–11, weakened by an exponential margin. -/
def Discrepancy (p : Params) : Prop :=
  ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∀ t : Target b,
    |factor t * (actual b - projected p b).coeff (index b t)| ≤ (A b).card * exp (-(b:ℝ))

/-- Analytic hypothesis from Sections 12–13. -/
def MainEvaluation (p : Params) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∀ t : Target b,
    |value p b t - mainTerm b| ≤ ε * mainTerm b
theorem error_scale {b : ℕ} (hb : 2 ≤ b) :
    ((b:ℝ)-1) * ((A b).card * exp (-(b:ℝ))) ≤ mainTerm b := by
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : 0 ≤ (b:ℝ)-1 := by linarith
  have bp : 0 < (b:ℝ) := by positivity
  have fp : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have h : exp (-(b:ℝ)) ≤ (b.factorial:ℝ) / (b:ℝ)^b := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_exp, log_div fp.ne' (by positivity), log_pow]
    have hs := Stirling.le_log_factorial_stirling (show b ≠ 0 by omega)
    have hl := Real.log_nonneg (show 1 ≤ (b:ℝ) by linarith)
    have hpi := Real.log_nonneg (show 1 ≤ 2 * π by linarith [Real.pi_gt_three])
    linarith
  rw [mul_left_comm, mainTerm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h1) (by positivity)

/-- Explicit two-input reduction. No nonemptiness of the sieve is needed. -/
theorem uniform_of_projection (p : Params) (hd : Discrepancy p) (hm : MainEvaluation p) : UniformCount := by
  intro ε hε
  obtain ⟨D,hD⟩ := hd
  obtain ⟨M,hM⟩ := hm (ε/2) (by positivity)
  obtain ⟨E,hE⟩ := exists_nat_gt (2/ε + 1)
  refine ⟨max (max D M) (max 2 E), ?_⟩
  intro b hf hb
  have h2 : 2 ≤ b := by omega
  have he : (E:ℝ) ≤ b := by exact_mod_cast (show E ≤ b by omega)
  have he' := (div_le_iff₀ hε).mp (show 2/ε ≤ (b:ℝ)-1 by linarith)
  have ha := error_scale h2
  have hr : (A b).card * exp (-(b:ℝ)) ≤ (ε/2) * mainTerm b := by
    have ht := mul_le_mul_of_nonneg_right he'
      (show 0 ≤ ((A b).card:ℝ) * exp (-(b:ℝ)) by positivity)
    linarith [mul_le_mul_of_nonneg_left ha hε.le]
  have hall (t : Target b) : |observed b t - mainTerm b| ≤ ε * mainTerm b := by
    have hev : Even b := by
      obtain ⟨k,hk,_,rfl⟩ := hf
      exact even_two.pow_of_ne_zero (by omega)
    have ht := (hD b hf (by omega) t).trans hr
    rw [discrepancy_eq p b t h2 hev] at ht
    have hs := hM b hf (by omega) t
    exact (abs_sub_le (observed b t) (value p b t) (mainTerm b)).trans (by linarith)
  refine ⟨?_, ?_⟩
  · rw [← observed_ordinary h2]
    exact hall none
  · intro p hp
    rw [← observed_swap p hp]
    exact hall _


theorem reduction (p : Params) (hd : Discrepancy p) (hm : MainEvaluation p) :
    Niceness.conj1 ∧ Tendsto observedRatio (atTop ⊓ 𝓟 powTwoFamily) (𝓝 4) := by
  have h := uniform_of_projection p hd hm
  exact ⟨(consequences h).1, ratio_tendsto_four_on_family h⟩

end Niceness.Audit.Joint
