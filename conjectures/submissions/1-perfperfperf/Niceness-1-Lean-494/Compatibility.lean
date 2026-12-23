import FiniteBound

/-!
# Exact compatibility for both inventories
Exchanging partners leaves the total label sum unchanged.
-/
noncomputable section
namespace Niceness.Audit.Joint
open Finset

theorem inventory_weight {b : ℕ} (he : Even b) (t : Target b) :
    ∑ i, inventory b t i * i.val = b * (b-1) / 2 := by
  rw [← Finset.sum_range_id]
  cases t with
  | none =>
    simp only [inventory, one_mul]
    exact Fin.sum_univ_eq_sum_range (fun a => a) b
  | some u =>
    obtain ⟨⟨i,j⟩,hm⟩ := u
    have hi : i < b/2 := (mem_swaps.mp hm).1
    have hj : j < b/2 := (mem_swaps.mp hm).2.1
    have hne : i ≠ j := (mem_swaps.mp hm).2.2
    change (∑ k : Fin b, qty i j k.val * k.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun a => qty i j a * a)]
    obtain ⟨m,hl⟩ := he
    have hb : b = 2*m := by omega
    have hi' : i < m := by omega
    have hj' : j < m := by omega
    rw [hb, paired_sum, paired_sum]
    have pair (k : ℕ) :
        qty i j (2*k)*(2*k) + qty i j (2*k+1)*(2*k+1) + (if k=i then 1 else 0)
          = (2*k + (2*k+1)) + (if k=j then 1 else 0) := by
      simp [qty, show (2*k+1)/2=k by omega]
      split_ifs <;> omega
    have hs := Finset.sum_congr (s₁ := range m) rfl (fun k _ => pair k)
    rw [sum_add_distrib, sum_add_distrib (f := fun k => 2*k+(2*k+1))] at hs
    simpa [hi',hj'] using hs

theorem list_weight {b : ℕ} (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    ∑ i : Fin b, w.count i.val * i.val = w.sum := by
  induction w with
  | nil => simp
  | cons a l ih =>
    have ha := hw a List.mem_cons_self
    have key := ih (fun d h => hw d (List.mem_cons_of_mem _ h))
    have q (i : Fin b) : (a::l).count i.val =
        l.count i.val + if i = ⟨a,ha⟩ then 1 else 0 := by
      by_cases h : a = i.val
      · simp [h]
      · simp [Fin.ext_iff, h, Ne.symm h]
    simp only [q, add_mul, sum_add_distrib, key, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ↓reduceIte, List.sum_cons]
    omega

theorem ofDigits_sum_mod {b : ℕ} (hb : 2 ≤ b) (l : List ℕ) :
    Nat.ofDigits b l ≡ l.sum [MOD b-1] := by
  have mod1 : b ≡ 1 [MOD b-1] := Nat.modEq_sub (by omega)
  induction l with
  | nil => simp [Nat.ModEq]
  | cons a l ih =>
    rw [Nat.ofDigits_cons, List.sum_cons]
    have e := mod1.mul ih
    rw [one_mul] at e
    exact (Nat.ModEq.refl a).add e

theorem shell_core_mod (p : Params) {b : ℕ} (hb : 2 ≤ b) (n j : ℕ) :
    (shell p b n j).sum + core p b n j ≡ n^j [MOD b-1] := by
  let w := Nat.digits b (n^j)
  let g := guard p b
  let k := width p b n j
  have h : core p b n j = Nat.ofDigits b ((w.drop g).take k) := by
    unfold core
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ hb,
        Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by omega)]
    · intro d hd
      exact Nat.digits_lt_base hb (List.mem_of_mem_drop hd)
  have eq : (shell p b n j).sum + ((w.drop g).take k).sum = w.sum := by
    have hr := congrArg List.sum (List.take_append_drop g w)
    have hs := congrArg List.sum (List.take_append_drop k (w.drop g))
    rw [List.sum_append] at hr
    rw [List.sum_append, List.drop_drop] at hs
    change (w.take g ++ w.drop (g+k)).sum + _ = _
    rw [List.sum_append]
    omega
  rw [h]
  apply ((Nat.ModEq.refl _).add (ofDigits_sum_mod hb _)).trans
  rw [eq]
  exact (modEq_digit_sum hb _).symm

theorem actual_compatible (p : Params) {b n : ℕ} (hb : 2 ≤ b) (he : Even b) (hn : n ∈ A b)
    (t : Target b) :
    (∑ i, exteriorCount p b n i * i.val) + (core p b n 2 + core p b n 3)
    ≡ ∑ i, inventory b t i * i.val [MOD b-1] := by
  have hl : ∀ d ∈ shell p b n 2 ++ shell p b n 3, d < b := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact shell_valid p hb n 2 d h
    · exact shell_valid p hb n 3 d h
  unfold exteriorCount
  rw [list_weight _ hl, List.sum_append, inventory_weight he, add_add_add_comm]
  exact ((shell_core_mod p hb n 2).add (shell_core_mod p hb n 3)).trans
    (((mem_sieveRoots hb (by decide : 0 < 2+3)).mp hn).2)

abbrev residual (p : Params) (b n : ℕ) (t : Target b) :=
  inventory b t - exteriorCount p b n

abbrev Orders (p : Params) (b n : ℕ) (t : Target b) :=
  Positions p b n ↪ Completion.Tokens (residual p b n t)

def readOrder {p : Params} {b n : ℕ} {t : Target b}
    (e : Orders p b n t) : Positions p b n → Fin b :=
  fun a => (e a).1

theorem fit_of_pos {p : Params} {b n : ℕ} {t : Target b}
    (hz : 0 < assignments p b n t) (i : Fin b) :
    exteriorCount p b n i ≤ inventory b t i := by
  by_contra! hh
  have h : Completion.Z (inventory b t) (exteriorCount p b n) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_of_lt hh)
  simp [assignments,h] at hz

theorem residual_card {p : Params} {b n : ℕ} {t : Target b} (hb : 2 ≤ b) (he : Even b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t) :
    Fintype.card (Completion.Tokens (residual p b n t)) = Fintype.card (Positions p b n) := by
  have hs := (size_facts p hb he hn hr t).1
  rw [← Completion.sum_freq (Completion.label (residual p b n t)), Completion.freq_label]
  apply Nat.add_left_cancel (n := ∑ i, exteriorCount p b n i)
  rw [← hs, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.add_sub_of_le (fit_of_pos hz i)

theorem freq_read {p : Params} {b n : ℕ} {t : Target b} (hb : 2 ≤ b) (he : Even b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    (e : Orders p b n t) :
    Completion.freq (readOrder e) = residual p b n t := by
  let f := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, (residual_card hb he hn hr hz).symm⟩)
  let d := Completion.label (residual p b n t)
  suffices Completion.freq (readOrder e) = Completion.freq d by
    exact this.trans (Completion.freq_label _)
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv f (fun _ => Iff.rfl))

def place (p : Params) (b n : ℕ) : Positions p b n → ℕ :=
  Sum.elim Fin.val Fin.val

theorem pair_value {p : Params} {b n : ℕ} (w : Positions p b n → Fin b) :
    (asPair p b n w).1 + (asPair p b n w).2 = Completion.value (place p b n) w := by
  unfold Completion.value asPair unpack
  rw [Fintype.sum_sum_type]
  simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd, finFunctionFinEquiv_apply, place,
    Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem order_mod {p : Params} {b n : ℕ} {t : Target b} (hb : 2 ≤ b) (he : Even b)
    (hn : n ∈ A b) (hr : Room p b n) (hz : 0 < assignments p b n t)
    (e : Orders p b n t) :
    (asPair p b n (readOrder e)).1 + (asPair p b n (readOrder e)).2
    ≡ core p b n 2 + core p b n 3 [MOD b-1] := by
  have hm : readOrder e ∈ Completion.completions (Positions p b n)
      (inventory b t) (exteriorCount p b n) := by
    simp only [Completion.completions, mem_filter, mem_univ, true_and]
    intro i
    rw [freq_read hb he hn hr hz]
    exact Nat.add_sub_of_le (fit_of_pos hz i)
  have hs := Completion.digit_sum (fun i : Fin b => i.val) hm
  simp only [smul_eq_mul] at hs
  have ha := actual_compatible p hb he hn t
  rw [← hs] at ha
  have ha' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ha
  rw [pair_value, ← ZMod.natCast_eq_natCast_iff,
      Completion.value_mod (by omega), ← Nat.cast_sum, ZMod.natCast_eq_natCast_iff]
  exact ha'.symm

end Niceness.Audit.Joint
