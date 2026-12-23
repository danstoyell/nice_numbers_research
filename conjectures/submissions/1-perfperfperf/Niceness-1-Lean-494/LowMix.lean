import LowFourier

/-!
# Mixing with arbitrary bounded word tests

For the low pairs at depth d the last block has length 16 ⌊d/96⌋.
Only its last pair is resampled. This permits the same numerical
parameters as Zeolite's low pair estimate, including the cost of
assigning separate signs to the two copies of a duplicated label.
-/

noncomputable section
namespace Niceness.Audit.Low
open Finset C3

def Bounded (V : List ℕ → ℝ) := ∀ v, 0 ≤ V v ∧ V v ≤ 1

def refresh (b : ℕ) (V : List ℕ → ℝ) (v : List ℕ) : ℝ :=
  (∑ i ∈ range b, ∑ j ∈ range b, V (v ++ [i,j])) / (b:ℝ)^2

def centered (b k : ℕ) (V : List ℕ → ℝ) (c : ℕ × ℕ) : ℝ :=
  let v := paired b k (residue (b^k) c)
  V (v ++ paired b 1 (highPart (b^k) c)) - refresh b V v

def error (b r k : ℕ) (U V : List ℕ → ℝ) (n : ℕ) : ℝ :=
  U (lowWord b r n) * (V (lowKeep b r k 1 n ++ lowFree b r k 1 n) -
    refresh b V (lowKeep b r k 1 n))

theorem refresh_bounded {b : ℕ} (hb : 0 < b) {V : List ℕ → ℝ} (hv : Bounded V) :
    Bounded (refresh b V) := by
  intro v
  unfold refresh
  refine ⟨div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => (hv _).1)
    (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  apply (sum_le_sum (fun i (_ : i ∈ range b) =>
    sum_le_sum (fun j (_ : j ∈ range b) => (hv (v ++ [i,j])).2))).trans
  simp [sq]

theorem center_bound {b : ℕ} (hb : 0 < b) {V : List ℕ → ℝ} (hv : Bounded V)
    (k : ℕ) (c : ℕ × ℕ) : ‖(centered b k V c : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  let v := paired b k (residue (b^k) c)
  have h₁ := hv (v ++ paired b 1 (highPart (b^k) c))
  have h₂ := refresh_bounded hb hv v
  change -1 ≤ V (v ++ paired b 1 (highPart (b^k) c)) - refresh b V v ∧
    V (v ++ paired b 1 (highPart (b^k) c)) - refresh b V v ≤ 1
  constructor <;> linarith

theorem center_zero {b : ℕ} (hb : 0 < b) (k : ℕ) (V : List ℕ → ℝ) :
    fiberZero (b^(k+1)) (b^k) (fun c => (centered b k V c : ℂ)) := by
  intro r hr
  rw [← Complex.ofReal_sum, pow_succ]
  let v := paired b k r
  let F : ℕ × ℕ → ℝ := fun y => V (v ++ paired b 1 y) - refresh b V v
  have h : (∑ c ∈ (lattice (b^k*b)).filter (fun c => residue (b^k) c = r),
      centered b k V c) = ∑ y ∈ lattice b, F y := by
    rw [← fiber_sum (by positivity : 0 < b^k) _ hr F]
    exact sum_congr rfl fun c hc => by simp only [centered,(mem_filter.mp hc).2,F,v]
  have hv : (∑ y ∈ lattice b, V (v ++ paired b 1 y)) =
      ∑ i ∈ range b, ∑ j ∈ range b, V (v ++ [i,j]) := by
    rw [lattice, sum_product]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      simp [paired,lowDigits,dig,Nat.mod_eq_of_lt (mem_range.mp hi),
        Nat.mod_eq_of_lt (mem_range.mp hj)]
  rw [h]
  unfold F
  rw [sum_sub_distrib,hv,sum_const,nsmul_eq_mul,lattice,card_product,card_range,
    Nat.cast_mul, ← sq, refresh, mul_div_cancel₀ _ (by positivity), sub_self, Complex.ofReal_zero]

theorem periodic {b : ℕ} (hb : 0 < b) (r x z : ℕ) :
    lowWord b r (b^r*z+x) = lowWord b r x := by
  have h : ∀ j : ℕ, (b^r*z+x)^j % (b^r) = x^j % (b^r) := by
    intro j
    apply Nat.ModEq.pow
    rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_left]
  unfold lowWord paired
  rw [← low_reduce hb ((b^r*z+x)^2), ← low_reduce hb ((b^r*z+x)^3), h,h,
    low_reduce hb,low_reduce hb]

theorem error_eq {b : ℕ} (hb : 0 < b) (r k : ℕ) (U V : List ℕ → ℝ) :
    ((∑ n ∈ range (b^(r+k+1)), error b r k U V n : ℝ) : ℂ) =
      (b:ℂ)^(k+1) * ∑ x ∈ range (b^r), (U (lowWord b r x):ℂ) *
        actualLine (b^r) (b^(k+1)) x (fun c => (centered b k V c:ℂ)) := by
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [add_assoc r k 1,pow_add b r,real_blocks,sum_comm,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold actualLine
  rw [Nat.cast_pow, mul_left_comm,mul_div_cancel₀ _ (by positivity),mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [error, periodic hb, add_comm (b^r*z), Complex.ofReal_mul]
  rfl

theorem weighted_line {b r k Y H R e j a : ℕ} (hb : 0 < b)
    (he : b^(k+1) = 2^e) (hj : b^k = 2^j) (ha : 2*a+1 ≤ j)
    (ht : k+1 ≤ r) (hy : 0 < Y) (hyp : Y < b^r) (hh : H < b^r*b^(k+1))
    (hu : 0 < H) (hr : 0 < R) {U V : List ℕ → ℝ} (hU : Bounded U) (hV : Bounded V) :
    |∑ n ∈ range (b^(r+k+1)), error b r k U V n| / (b:ℝ)^(r+k+1) ≤
      mixCost (b^r) (b^(k+1)) Y H R a / (b:ℝ)^r := by
  have hz := center_zero hb k V
  rw [he,hj] at hz
  have hw : ∀ x ∈ range (b^r), ‖(U (lowWord b r x):ℂ)‖ ≤ 1 := by
    intro x _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hU _).1]
    exact (hU _).2
  have h := low_pair_bound ha (by positivity : 0 < b^r) hy
    (by rw [← he]; exact Nat.pow_dvd_pow b ht : 2^e ∣ b^r) hyp
    (by rwa [← he] : H < b^r*2^e) hu hr hz (fun c _ => center_bound hb hV k c) _ hw
  have he' : (2:ℝ)^e = ((b^(k+1):ℕ):ℝ) := by exact_mod_cast he.symm
  rw [he',← he] at h
  have hh' := Real.le_sqrt_of_sq_le h
  rw [← Real.norm_eq_abs,← Complex.norm_real,error_eq hb,norm_mul,Complex.norm_pow,
    Complex.norm_natCast, add_assoc r k 1, pow_add (b:ℝ) r, mul_comm ((b:ℝ)^r),
    mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right hh' (by positivity)

/-- The low-end block estimate, already including the sign and normalization
losses. The functions U,V may be arbitrary real tests in [0,1]. -/
theorem block_mix {b s r u k : ℕ} (hs : 8192 ≤ s) (he : b=2^s)
    (hu : 12 ≤ u) (hr : 80*u ≤ r) (hr' : r+16*u ≤ 192*u) (hk : k+1=16*u)
    {U V : List ℕ → ℝ} (hU : Bounded U) (hV : Bounded V) :
    16 * (16:ℝ)^(r+k+1) * (|∑ n ∈ range (b^(r+k+1)), error b r k U V n| /
      (b:ℝ)^(r+k+1)) ≤ 1/(b:ℝ)^3 := by
  have hb : 1 < b := by rw [he]; exact Nat.one_lt_pow (by omega) (by decide)
  let X := b^u
  let R := b^(r-u)
  have hx : 1 < X := Nat.one_lt_pow (by omega) hb
  have hp : X^80 ≤ b^r := by
    unfold X
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have ht : (divisorsOf (b^r)).card ≤ X := by
    unfold X
    rw [he]
    exact block_divisors hs hu (by omega)
  have hR : 0 < R := by unfold R; positivity
  have hP : b^r = X*R := by
    unfold X R
    rw [← pow_add,Nat.add_sub_of_le (by omega : u ≤ r)]
  have ha : 2^(s*u)=X := by unfold X; rw [he,pow_mul]
  have hsmall := absorb_signs hs hu (show r+k+1 ≤ 192*u by omega)
  rw [← he] at hsmall
  have hcost := rate_step hx.le hp ht hR hP ha (by omega : 0 < b) hsmall
  have hm : b^(k+1) = X^16 := by unfold X; rw [← pow_mul,show k+1=u*16 by omega]
  have h₁ : b^(k+1) = 2^(s*(k+1)) := by rw [he,pow_mul]
  have h₂ : b^k = 2^(s*k) := by rw [he,pow_mul]
  have h₃ : 2*(s*u)+1 ≤ s*k := by nlinarith [Nat.mul_le_mul_left s (show 2*u+1 ≤ k by omega)]
  have h₄ : X^48 < b^r := (Nat.pow_lt_pow_right hx (by decide : 48 < 80)).trans_le hp
  have h₅ : X^18 < b^r*b^(k+1) := by
    apply (Nat.pow_lt_pow_right hx (by decide : 18 < 48)).trans
    exact h₄.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h := weighted_line (by omega : 0 < b) h₁ h₂ h₃ (by omega)
    (by positivity) h₄ h₅ (by positivity) hR hU hV
  rw [hm] at h
  rw [Nat.cast_pow (α := ℝ) b r] at hcost
  have hscale : 16 * (16:ℝ)^(r+k+1) ≤ 20^(2*(r+k+1)) := by
    rw [pow_mul]
    calc
      16 * (16:ℝ)^(r+k+1) ≤ 16^(r+k+1) * 16^(r+k+1) := by gcongr; exact le_self_pow₀ (by norm_num) (by omega)
      _ = (16*16)^(r+k+1) := (mul_pow _ _ _).symm
      _ ≤ (20^2)^(r+k+1) := by gcongr; norm_num
  exact (mul_le_mul hscale h (by positivity) (by positivity)).trans hcost

end Niceness.Audit.Low
