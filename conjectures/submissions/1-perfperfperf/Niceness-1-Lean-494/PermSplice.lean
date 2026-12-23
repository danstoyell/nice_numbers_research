import PermProjection

/-!
# Positionwise factorization of a product on the spliced words

The two core intervals are embedded in the full list of b positions. Outside
these intervals the value of every mask is independent of both input integers.
-/
noncomputable section
namespace Niceness.Audit.Circle
open Finset Joint Joint.Perm

variable {p : Params} {b n j : ℕ}

theorem splice_length (h : 2*guard p b ≤ len b (n^j)) (y : ℕ) :
    (splice p b n j y).length = len b (n^j) := by
  simp only [splice, List.length_append, List.length_take, lowDigits, List.length_map,
    List.length_range, List.length_drop, width]
  unfold len at *
  omega

theorem splice_read (h : 2*guard p b ≤ len b (n^j)) (y : ℕ)
    (i : Fin (width p b n j)) :
    (splice p b n j y)[guard p b + i.val]? = some (dig b y i.val) := by
  have left : ((Nat.digits b (n^j)).take (guard p b)).length = guard p b := by
    rw [List.length_take]; unfold len at h; omega
  have inside : guard p b + i.val <
      ((Nat.digits b (n^j)).take (guard p b) ++ lowDigits b y (width p b n j)).length := by
    rw [List.length_append,left,lowDigits,List.length_map,List.length_range]
    omega
  unfold splice
  rw [List.getElem?_append_left inside, List.getElem?_append_right (by omega),left,
    Nat.add_sub_cancel_left, lowDigits,List.getElem?_map,List.getElem?_range i.isLt]
  rfl

theorem splice_outside (h : 2*guard p b ≤ len b (n^j)) (y : ℕ)
    {i : ℕ} (hi : i < guard p b ∨ guard p b + width p b n j ≤ i) :
    (splice p b n j y)[i]? = (splice p b n j 0)[i]? := by
  have left : ((Nat.digits b (n^j)).take (guard p b)).length = guard p b := by
    rw [List.length_take]; unfold len at h; omega
  have total (a : ℕ) :
      ((Nat.digits b (n^j)).take (guard p b) ++ lowDigits b a (width p b n j)).length =
        guard p b + width p b n j := by
    rw [List.length_append,left,lowDigits,List.length_map,List.length_range]
  unfold splice
  rcases hi with hi|hi
  · rw [List.getElem?_append_left (by rw [total]; omega),
      List.getElem?_append_left (by rw [left]; omega),
      List.getElem?_append_left (by rw [total]; omega),
      List.getElem?_append_left (by rw [left]; omega)]
  · rw [List.getElem?_append_right (by rwa [total]),
      List.getElem?_append_right (by rwa [total]),total,total]

def address (hl : len b (n^2) + len b (n^3) = b) (_hr : Room p b n) :
    Positions p b n ↪ Fin b where
  toFun := Sum.elim (fun i => ⟨guard p b + i.val, by
                         have h := i.isLt; unfold width at h; omega⟩)
                    (fun i => ⟨len b (n^2) + (guard p b + i.val), by
                         have h := i.isLt; unfold width at h; omega⟩)
  inj' := by
    intro x y hx
    cases x with
    | inl a =>
      cases y with
      | inl c => simp [Fin.ext_iff] at hx; exact congrArg _ (Fin.ext hx)
      | inr c =>
        simp [Fin.ext_iff] at hx
        have h := a.isLt
        unfold width at h
        omega
    | inr a =>
      cases y with
      | inl c =>
        simp [Fin.ext_iff] at hx
        have h := c.isLt
        unfold width at h
        omega
      | inr c => simp [Fin.ext_iff] at hx; exact congrArg _ (Fin.ext hx)

theorem inside_read (hl : len b (n^2) + len b (n^3) = b) (hr : Room p b n)
    (z : Fin (b^width p b n 2) × Fin (b^width p b n 3)) (i : Positions p b n) :
    sample b (rewritten p b n (z.1.val,z.2.val)) (address hl hr i) = unpack p b n z i := by
  apply Fin.ext
  cases i with
  | inl i =>
    have hi : guard p b + i.val < (splice p b n 2 z.1.val).length := by
      rw [splice_length hr.1]
      have h := i.isLt; unfold width at h; omega
    change (((splice p b n 2 z.1.val ++ splice p b n 3 z.2.val)[guard p b+i.val]?).getD 0)%b =
      dig b z.1.val i.val
    rw [List.getElem?_append_left hi,splice_read hr.1]
    simp [dig]
  | inr i =>
    have hi : (splice p b n 2 z.1.val).length ≤ len b (n^2) + (guard p b + i.val) := by
      rw [splice_length hr.1]; omega
    change (((splice p b n 2 z.1.val ++ splice p b n 3 z.2.val)[len b (n^2) +
      (guard p b+i.val)]?).getD 0)%b = dig b z.2.val i.val
    rw [List.getElem?_append_right hi,splice_length hr.1,Nat.add_sub_cancel_left,
      splice_read hr.2]
    simp [dig]


theorem splice_original (h : 2*guard p b ≤ len b (n^j)) (y : ℕ)
    {i : ℕ} (hi : i < guard p b ∨ guard p b + width p b n j ≤ i) :
    (splice p b n j y)[i]? = (Nat.digits b (n^j))[i]? := by
  have left : ((Nat.digits b (n^j)).take (guard p b)).length = guard p b := by
    rw [List.length_take]; unfold len at h; omega
  have total : ((Nat.digits b (n^j)).take (guard p b) ++ lowDigits b y (width p b n j)).length =
        guard p b + width p b n j := by
    rw [List.length_append,left,lowDigits,List.length_map,List.length_range]
  unfold splice
  rcases hi with hi|hi
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hi]
  · rw [List.getElem?_append_right (by omega), total, List.getElem?_drop, Nat.add_sub_of_le hi]

theorem outside_read (hl : len b (n^2) + len b (n^3) = b) (hr : Room p b n)
    (z : ℕ × ℕ) (i : Fin b) (hi : i ∉ slots (address hl hr)) :
    sample b (rewritten p b n z) i = sample b (word b 2 3 n) i := by
  apply Fin.ext
  simp only [sample,rewritten,word]
  by_cases he : i.val < len b (n^2)
  · have out : i.val < guard p b ∨ guard p b + width p b n 2 ≤ i.val := by
      by_contra! h
      apply hi
      refine mem_map.mpr ⟨Sum.inl ⟨i.val - guard p b,by omega⟩,mem_univ _, Fin.ext ?_⟩
      exact Nat.add_sub_of_le h.1
    rw [List.getElem?_append_left (by rwa [splice_length hr.1]),
      List.getElem?_append_left he, splice_original hr.1 _ out]
  · have out : i.val - len b (n^2) < guard p b ∨
        guard p b + width p b n 3 ≤ i.val - len b (n^2) := by
      by_contra! h
      apply hi
      refine mem_map.mpr ⟨Sum.inr ⟨i.val-len b (n^2) - guard p b,by omega⟩,mem_univ _, Fin.ext ?_⟩
      change len b (n^2) + (guard p b + (i.val-len b (n^2)-guard p b)) = i.val
      omega
    have hle := le_of_not_gt he
    rw [List.getElem?_append_right (by rwa [splice_length hr.1]),
      List.getElem?_append_right hle, splice_length hr.1, splice_original hr.2 _ out]
    rfl

theorem dig_core (p : Params) (b n j : ℕ) (i : Fin (width p b n j)) :
    dig b (core p b n j) i.val = dig b (n^j) (guard p b + i.val) := by
  have eq : b ^ width p b n j = b^i.val * b^(width p b n j - i.val) := by
    rw [← pow_add,Nat.add_sub_of_le i.isLt.le]
  unfold dig core
  rw [eq, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega :
    width p b n j - i.val ≠ 0)), Nat.div_div_eq_div_mul, pow_add]

theorem center_decode (hl : len b (n^2) + len b (n^3) = b) (hr : Room p b n)
    (hb : 2 ≤ b) :
    asPair p b n (fun i => sample b (word b 2 3 n) (address hl hr i)) = center p b n := by
  let z : Fin (b^width p b n 2) × Fin (b^width p b n 3) :=
    (⟨core p b n 2, Nat.mod_lt _ (by positivity)⟩,
     ⟨core p b n 3, Nat.mod_lt _ (by positivity)⟩)
  have eq : (fun i => sample b (word b 2 3 n) (address hl hr i)) = unpack p b n z := by
    funext i
    apply Fin.ext
    cases i with
    | inl i =>
      have h : guard p b + i.val < (Nat.digits b (n^2)).length := by
        have h := i.isLt; unfold width len at h; omega
      change ((Nat.digits b (n^2) ++ Nat.digits b (n^3))[guard p b+i.val]?).getD 0 % b =
        dig b (core p b n 2) i.val
      rw [List.getElem?_append_left h, dig_core, ← List.getD_eq_getElem?_getD,Nat.getD_digits _ _ hb]
      simp [dig]
    | inr i =>
      change ((Nat.digits b (n^2) ++ Nat.digits b (n^3))[len b (n^2)+(guard p b+i.val)]?).getD 0 % b =
        dig b (core p b n 3) i.val
      rw [List.getElem?_append_right (by unfold len; omega), show len b (n^2) +
          (guard p b+i.val) - (Nat.digits b (n^2)).length = guard p b+i.val by unfold len; omega,
        dig_core, ← List.getD_eq_getElem?_getD, Nat.getD_digits _ _ hb]
      simp [dig]
  rw [eq,asPair,Equiv.symm_apply_apply]
  rfl

end Niceness.Audit.Circle
