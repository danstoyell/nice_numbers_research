import IntegralFunctional
import FiniteBound

/-!
# The contour and the actual arithmetic discrepancy

The normalization by the number of sieve roots is harmless even if this
number is zero. There is no replacement of a digit or change of inventory
in this comparison.
-/

noncomputable section
namespace Niceness.Audit.Circle
open Finset Real Joint

variable {b : ℕ}

/-- On valid words this returns exactly the list entries, in order. -/
def sample (b : ℕ) (w : List ℕ) : Word b :=
  fun i => ⟨(w[i.val]?.getD 0) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem sample_freq {w : List ℕ} (hw : ∀ d ∈ w, d < b) (hl : w.length = b) (i : Fin b) :
    Completion.freq (sample b w) i = w.count i.val := by
  have he : List.ofFn (fun j => (sample b w j).val) = w := by
    apply List.ext_getElem (by simp [hl])
    intro j hj hj'
    simpa [sample, List.getElem?_eq_getElem hj'] using
      Nat.mod_eq_of_lt (hw w[j] (List.getElem_mem hj'))
  calc
    _ = (List.ofFn (fun j => (sample b w j).val)).count i.val := by
      simp [Completion.freq, Fintype.card_subtype, Fin.val_inj]
    _ = _ := by rw [he]

theorem sample_indicator {w : List ℕ} (hw : ∀ d ∈ w, d < b) (hl : w.length = b)
    (he : Even b) (t : Target b) :
    (factor t : ℂ) * indicator (inventory b t) (sample b w) = (test b t w : ℂ) := by
  rw [test_indicator he t w hw, indicator]
  simp_rw [sample_freq hw hl]
  split_ifs <;> simp

def functional (p : Params) (b : ℕ) : Test b where
  toFun f := ((∑ n ∈ A b, f (sample b (word b 2 3 n))) -
      ∑ n ∈ A b, ∑ z ∈ strings p b n, (weight p b n z : ℂ) * f (sample b (rewritten p b n z))) /
      (A b).card
  map_add' := by
    intro f g
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (↑(weight _ _ _ _) : ℂ) c]
    rw [← mul_sum, ← mul_div_assoc, mul_sub]
    simp_rw [mul_sum]

theorem observed_apply (hb : 2 ≤ b) (he : Even b) (t : Target b) :
    (factor t : ℂ) * (∑ n ∈ A b, indicator (inventory b t) (sample b (word b 2 3 n))) =
      (observed b t : ℂ) := by
  rw [mul_sum, observed, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n hn
  apply sample_indicator _ _ he t
  · intro d hd
    rcases List.mem_append.mp hd with h|h <;> exact Nat.digits_lt_base hb h
  · rw [word, List.length_append]
    exact ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1

theorem value_apply (p : Params) (hb : 2 ≤ b) (he : Even b)
    (hr : ∀ n ∈ A b, Room p b n) (t : Target b) :
    (factor t : ℂ) * (∑ n ∈ A b, ∑ z ∈ strings p b n, (weight p b n z : ℂ) *
      indicator (inventory b t) (sample b (rewritten p b n z))) = (value p b t : ℂ) := by
  rw [mul_sum, value, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n hn
  rw [mul_sum, localValue, Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_left_comm, Complex.ofReal_mul]
  congr 1
  apply sample_indicator _ _ he t
  · intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact splice_valid p hb n 2 z.1 d h
    · exact splice_valid p hb n 3 z.2 d h
  · have hw := ((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).1
    have hh := hr n hn
    simp only [rewritten, splice, List.length_append, List.length_take, List.length_drop,
      lowDigits, List.length_map, List.length_range, width]
    unfold Room at hh
    unfold len at hw hh ⊢
    omega

theorem functional_eq (p : Params) (hb : 2 ≤ b) (he : Even b)
    (hr : ∀ n ∈ A b, Room p b n) (t : Target b) :
    |factor t * (actual b - projected p b).coeff (index b t)| =
      |factor t| * (A b).card * ‖functional p b (indicator (inventory b t))‖ := by
  rw [discrepancy_eq p b t hb he]
  by_cases hA : (A b).Nonempty
  · have hA' : ((A b).card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
    have h : ((observed b t - value p b t : ℝ) : ℂ) =
        (factor t : ℂ) * (A b).card * functional p b (indicator (inventory b t)) := by
      simp only [functional, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_assoc, mul_div_cancel₀ _ hA', mul_sub, observed_apply hb he,
        value_apply p hb he hr, Complex.ofReal_sub]
    simpa only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] using congrArg norm h
  · simp [not_nonempty_iff_eq_empty.mp hA, observed, value]

theorem inventory_exceptional (t : Target b) : exceptional univ (inventory b t) ≤ 4 := by
  cases t with
  | none => simp [exceptional, inventory]
  | some u =>
    obtain ⟨⟨i,j⟩,hm⟩ := u
    have ha : i < b/2 ∧ j < b/2 ∧ i ≠ j := mem_swaps.mp hm
    let x : Fin b := ⟨2*i, by omega⟩
    let y : Fin b := ⟨2*i+1, by omega⟩
    let z : Fin b := ⟨2*j, by omega⟩
    let v : Fin b := ⟨2*j+1, by omega⟩
    apply le_trans (b := ({x,y,z,v} : Finset (Fin b)).card)
    · apply card_le_card
      intro d hd
      have ht := (mem_filter.mp hd).2
      simp only [inventory, qty] at ht
      simp only [mem_insert, mem_singleton, Fin.ext_iff, x, y, z, v]
      split_ifs at ht <;> omega
    · exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_singleton _).le)))))

end Niceness.Audit.Circle
