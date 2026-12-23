import WeylLarge
import ManyPolynomial

/-!
# Heights of the nonconstant modes in the exceptional-position estimate

The denominator is the full power scale. Removing the two ends leaves
large common divisibility and a small absolute size of every frequency.
-/
noncomputable section
namespace Niceness.Audit.Many
open Finset JointHeight

variable {I : Type} [Fintype I] {b m H r : ℕ} {X : ℝ}

def pack (b : ℕ) (a : I → ℕ) (u : I → Fin H) : ℕ :=
  ∑ i, (u i).val * b^(a i)

theorem pack_inj {a : I → ℕ} (ha : Function.Injective a) (hat : ∀ i, a i ≤ m)
    (hb : 0 < b) (hh : H ≤ b) :
    Function.Injective (pack (H := H) b a) := by
  classical
  let e : I ↪ Fin (m+1) := ⟨fun i => ⟨a i,Nat.lt_succ_of_le (hat i)⟩,
    fun _ _ h => ha (congrArg Fin.val h)⟩
  let f := fun u : I → Fin H => Function.extend e (fun i => (u i).castLE hh)
    (fun _ => (⟨0,hb⟩ : Fin b))
  have val (u : I → Fin H) (i : I) : (f u (e i)).val = (u i).val := by
    unfold f
    rw [e.injective.extend_apply]
    rfl
  have eq (u : I → Fin H) : (finFunctionFinEquiv (f u)).val = pack b a u := by
    rw [finFunctionFinEquiv_apply,←sum_subset (subset_univ (univ.map e)) _,sum_map]
    · exact sum_congr rfl fun i _ => by rw [val]; rfl
    intro j _ hn
    have h : ¬ ∃ i, e i = j := by
      rintro ⟨i,rfl⟩
      exact hn (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    unfold f
    rw [Function.extend_apply' _ _ _ h]
    simp
  intro u v he
  rw [←eq,←eq] at he
  have huv := finFunctionFinEquiv.injective (Fin.ext he)
  exact funext fun i => Fin.ext (by rw [←val,←val,huv])

theorem pack_dvd {a : I → ℕ} (ha : ∀ i, r ≤ a i) (u : I → Fin H) :
    b^r ∣ pack b a u := by
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right (pow_dvd_pow b (ha i)) _

theorem pack_upper {a : I → ℕ} (ha : ∀ i, a i + r ≤ m)
    (hb : 0 < b) (u : I → Fin H) :
    b^r * pack b a u ≤ Fintype.card I * H * b^m := by
  rw [pack,mul_sum,mul_assoc (Fintype.card I)]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (show (∑ i, b^r*((u i).val*b^a i)) ≤ ∑ _i : I, H*b^m from by
      apply sum_le_sum
      intro i _
      rw [mul_left_comm,mul_comm (b^r),←pow_add]
      exact Nat.mul_le_mul (u i).isLt.le (Nat.pow_le_pow_right hb (ha i)))

theorem height_from_bounds {A R : ℕ} {k : ℤ} {D : ℝ}
    (hk : k ≠ 0) (hd : (R:ℤ) ∣ k) (hR : 0 < R) (hD : 0 ≤ D)
    (hu : (R:ℝ) * |(k:ℝ)| ≤ D*A)
    (hx : X ≤ R) (hx' : 2*X*D ≤ R) (ha : 2*X ≤ A) :
    ¬ HeightBelow A k X := by
  rintro ⟨d,p,hd',h⟩
  obtain ⟨hdx,hnear⟩ := max_lt_iff.mp h
  by_cases hp : p = 0
  · rw [hp,Int.cast_zero,zero_mul,sub_zero,abs_mul,Nat.abs_cast] at hnear
    have hk' : (R:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hk) ((dvd_abs _ _).mpr hd)
    exact (not_lt_of_ge (hx.trans (hk'.trans (le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast hd' : (1:ℝ) ≤ d))))) hnear
  have hsmall : 2*((d:ℝ)*|(k:ℝ)|) ≤ A := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by positivity)
    calc
      _ = 2*(d:ℝ)*(R*|(k:ℝ)|) := by ring
      _ ≤ 2*(d:ℝ)*(D*A) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2*(d:ℝ)*D*A := by ring
      _ ≤ R*(A:ℝ) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx.le (by norm_num)) hD).trans hx')
        (by positivity)
  have pl : (1:ℝ) ≤ |(p:ℝ)| := by
    rw [←Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |p| by have := abs_pos.mpr hp; omega)
  have tri := abs_add_le ((d:ℝ)*k - p*A) (-(d:ℝ)*k)
  rw [neg_mul,show (d:ℝ)*k - p*A + -(d*k:ℝ) = -(p*A) by ring,abs_neg,abs_neg,abs_mul,Nat.abs_cast,abs_mul,Nat.abs_cast] at tri
  linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) A) pl]

theorem high_pack {a : I → ℕ} (ha : Function.Injective a)
    (lo : ∀ i, r ≤ a i) (hi : ∀ i, a i + r ≤ m)
    (hb : 0 < b) (hh : H ≤ b) {u v : I → Fin H} (hne : u ≠ v)
    (hx : X ≤ ((b^r:ℕ):ℝ)) (hx' : 2*X*(Fintype.card I * (H:ℝ)) ≤ ((b^r:ℕ):ℝ))
    (hA : 2*X ≤ ((b^m:ℕ):ℝ)) :
    ¬ HeightBelow (b^m:ℕ) ((pack b a u:ℤ) - pack b a v) X := by
  have hne' : (pack b a u:ℤ) - pack b a v ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (pack_inj ha (fun i => (Nat.le_add_right _ _).trans (hi i))
      hb hh (by exact_mod_cast he)))
  have hdiv : ((b^r:ℕ):ℤ) ∣ ((pack b a u:ℤ) - pack b a v) :=
    dvd_sub (by exact_mod_cast (pack_dvd (b := b) lo u)) (by exact_mod_cast (pack_dvd (b := b) lo v))
  apply height_from_bounds hne' hdiv (by positivity) (by positivity) _ hx hx' hA
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,←abs_of_nonneg
    (show 0 ≤ ((b^r:ℕ):ℝ) by positivity),←abs_mul,mul_sub]
  have bound (w : I → Fin H) :
      ((b^r:ℕ):ℝ) * pack b a w ≤ Fintype.card I * (H:ℝ) * ((b^m:ℕ):ℝ) := by
    exact_mod_cast pack_upper hi hb w
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (bound u),
    (sub_le_self _ (by positivity)).trans (bound v)⟩

end Niceness.Audit.Many
