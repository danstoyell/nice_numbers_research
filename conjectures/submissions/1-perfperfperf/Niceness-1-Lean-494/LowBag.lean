import LowCurve
import LowExterior

/-! # Token inventories in the leading-curve comparison -/
noncomputable section
namespace Niceness.C3
open Finset Audit Audit.Low Audit.Completion

structure Bag where
  b : ℕ
  ν : Fin b → ℕ
  bound : Completion.D ν ≤ 4
  small : Low.size ν ≤ b

def Bag.card (D : Bag) := Low.size D.ν

def Bag.sub (D : Bag) (P : Finset (Tokens D.ν)) : Bag where
  b := D.b
  ν := portion D.ν P
  bound := (D_mono (portion_le D.ν P)).trans D.bound
  small := (sum_le_sum (fun i _ => portion_le D.ν P i)).trans D.small

def Bag.empty (b : ℕ) : Bag :=
  ⟨b,fun _ => 0,by simp [Completion.D],by simp [Low.size]⟩

def pass (D : Bag) (w : List ℕ) := weight D.ν w / 4

theorem pass_bounds (D : Bag) (w : List ℕ) : 0 ≤ pass D w ∧ pass D w ≤ 1 := by
  have h := weight_bounds D.bound w
  unfold pass
  constructor <;> linarith

theorem pass_perm (D : Bag) {u v : List ℕ} (h : u.Perm v) :
    pass D u = pass D v := by rw [pass,pass,weight_perm D.ν h]

def valid (b : ℕ) (w : List ℕ) := ∀ i ∈ w, i < b

theorem valid_cat {b : ℕ} {u v : List ℕ} (hu : valid b u) (hv : valid b v) :
    valid b (u++v) := fun i hi => (List.mem_append.mp hi).elim (hu i) (hv i)

theorem valid_low {b : ℕ} (hb : 0 < b) (k x : ℕ) : valid b (lowDigits b x k) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.mod_lt _ hb

theorem pass_digit {b : ℕ} (hb : 0 < b) (D : Bag) (hd : D.b=b)
    (w : List ℕ) (hw : valid b w) (t : ℕ) :
    (∑ x ∈ range (b^t), pass D (w ++ lowDigits b x t)) =
     (↑((D.card - w.length).descFactorial t):ℝ) * pass D w := by
  subst b
  induction t with
  | zero => simp [lowDigits]
  | succ t ih =>
    rw [pow_succ,real_blocks,sum_comm]
    have h (x : ℕ) (hx : x ∈ range (D.b^t)) :
        (∑ i ∈ range D.b, pass D (w ++ lowDigits D.b (D.b^t*i+x) (t+1))) =
        pass D (w ++ lowDigits D.b x t) * ↑(D.card - (w.length+t)) := by
      have ha := add_digit D.ν _ (valid_cat hw (valid_low hb t x))
      have hword (i : ℕ) (hi : i ∈ range D.b) :
          w ++ lowDigits D.b (D.b^t*i+x) (t+1) = (w ++ lowDigits D.b x t) ++ [i] := by
        rw [low_cat, add_comm (D.b^t*i), ← low_reduce hb (x+D.b^t*i),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hx),
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.mp hx)]
        simp [lowDigits,dig,Nat.mod_eq_of_lt (mem_range.mp hi)]
      rw [sum_congr rfl (fun i hi => congrArg (pass D) (hword i hi))]
      simp only [pass,← sum_div,ha,List.length_append]
      have he : (lowDigits D.b x t).length = t := by simp [lowDigits]
      rw [he, Bag.card]
      ring
    rw [sum_congr rfl h, ← sum_mul, ih,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
    ring

theorem pass_pair {b : ℕ} (hb : 0 < b) (D : Bag) (hd : D.b=b)
    (w : List ℕ) (hw : valid b w) (t : ℕ) :
    (∑ z ∈ lattice (b^t), pass D (w ++ paired b t z)) =
      ((b^t:ℕ):ℝ)^2 * (fill b (D.card-w.length) (2*t) * pass D w) := by
  rw [lattice,sum_product]
  have h (x : ℕ) : (∑ y ∈ range (b^t),pass D (w ++ paired b t (x,y))) =
      (↑((D.card-w.length-t).descFactorial t):ℝ) * pass D (w ++ lowDigits b x t) := by
    simp only [paired,← List.append_assoc]
    rw [pass_digit hb D hd _ (valid_cat hw (valid_low hb t x)),List.length_append,
      show (lowDigits b x t).length = t by simp [lowDigits], Nat.sub_sub]
  simp only [h,← mul_sum,pass_digit hb D hd w hw]
  have hj := Nat.descFactorial_mul_descFactorial (n := D.card-w.length) (k := t)
    (m := t+t) (by omega)
  rw [Nat.add_sub_cancel_left] at hj
  rw [fill,two_mul,← hj,Nat.cast_mul,Nat.cast_pow,pow_add,sq]
  field_simp

def signError (b k : ℕ) (D : Bag) (P : Finset (Tokens D.ν)) (u v w : List ℕ) :=
  pass (D.sub P) u * (pass (D.sub Pᶜ) (v++w) -
    fill b ((D.sub Pᶜ).card-v.length) k * pass (D.sub Pᶜ) v)

def multiplier (D : Bag) (m : ℕ) : ℝ :=
  (Fintype.card (Finset (Tokens D.ν)) : ℝ) / (4 * 2^m)

theorem one_sign (D : Bag) {u v : List ℕ}
    (hu : valid D.b u) (hv : valid D.b v) {m : ℕ} (hl : u.length + v.length = m) :
    (∑ P : Finset (Tokens D.ν), pass (D.sub P) u * pass (D.sub Pᶜ) v) =
      multiplier D m * pass D (u++v) := by
  have h := sign_identity D.ν hu hv
  rw [hl,div_eq_iff (by positivity)] at h
  unfold pass multiplier
  simp only [Bag.sub,div_mul_div_comm,← sum_div,h]
  ring

theorem sign_average (D : Bag) (hb : 0 < D.b) {u v w : List ℕ}
    (hu : valid D.b u) (hv : valid D.b v) (hw : valid D.b w)
    {m t : ℕ} (hm : (u++v).length = m) (ht : w.length = 2*t) :
    (∑ P : Finset (Tokens D.ν), signError D.b (2*t) D P u v w) =
      multiplier D (m+2*t) *
      (pass D ((u++v)++w) - fill D.b (D.card-m) (2*t) * pass D (u++v)) := by
  have hxm {z : List ℕ} (hz : z.length = 2*t) : u.length + (v++z).length = m+2*t := by
    rw [List.length_append] at hm
    rw [List.length_append,hz,← add_assoc,hm]
  let F := fun P : Finset (Tokens D.ν) =>
    fill D.b ((D.sub Pᶜ).card-v.length) (2*t) * pass (D.sub Pᶜ) v
  let c := ((D.b^t:ℕ):ℝ)^2
  have hsum : (∑ P : Finset (Tokens D.ν), pass (D.sub P) u * F P) =
      multiplier D (m+2*t) * (fill D.b (D.card-m) (2*t) * pass D (u++v)) := by
    have hc : 0 < c := by unfold c; positivity
    apply (mul_right_cancel₀ hc.ne')
    conv_rhs => rw [mul_assoc,mul_comm _ c]
    have he := pass_pair hb D rfl _ (valid_cat hu hv) t
    rw [hm] at he
    change _ = multiplier D (m+2*t) * (((D.b^t:ℕ):ℝ)^2 * _)
    rw [← he,mul_sum,sum_mul]
    have hp (P : Finset (Tokens D.ν)) :
        pass (D.sub P) u * F P * c =
        ∑ z ∈ lattice (D.b^t), pass (D.sub P) u * pass (D.sub Pᶜ) (v ++ paired D.b t z) := by
      rw [← mul_sum,pass_pair hb (D.sub Pᶜ) rfl _ hv]
      unfold c F
      ring
    simp only [hp]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [one_sign D hu (valid_cat hv (paired_valid hb _ _)) (hxm (pair_len _ _ _)),
      List.append_assoc]
  unfold signError
  simp only [mul_sub,sum_sub_distrib]
  rw [one_sign D hu (valid_cat hv hw) (hxm ht),← List.append_assoc]
  exact congrArg (fun x => multiplier D (m+2*t) * pass D ((u++v)++w) - x) hsum


theorem normalized_transfer {α : Type} {b m t : ℕ} (D : Bag) (hd : D.b=b)
    (s : Finset α) (p : α → ℝ) (u v w : α → List ℕ)
    (hm : ∀ i ∈ s, (u i ++ v i).length = m) (hk : ∀ i ∈ s, (w i).length = 2*t)
    (hu : ∀ i ∈ s, valid b (u i)) (hv : ∀ i ∈ s, valid b (v i)) (hw : ∀ i ∈ s, valid b (w i))
    (hb : 0 < b) (hs : b ≤ 2*(D.card-(m+2*t))) {ε : ℝ} (hε : 0 ≤ ε)
    (mix : ∀ P : Finset (Tokens D.ν),
      |∑ i ∈ s, p i * signError b (2*t) D P (u i) (v i) (w i)| ≤ ε) :
    |(∑ i ∈ s, p i * pass D ((u i ++ v i) ++ w i))/fill b D.card (m+2*t) -
      (∑ i ∈ s, p i * pass D (u i ++ v i))/fill b D.card m| ≤ 20^(m+2*t)*ε := by
  subst b
  by_cases ht : t = 0
  · subst t
    have heq : (∑ i ∈ s, p i * pass D ((u i ++ v i) ++ w i)) =
        ∑ i ∈ s, p i * pass D (u i ++ v i) := by
      exact sum_congr rfl fun i hi => by
        simp [List.length_eq_zero_iff.mp (show (w i).length = 0 by simpa using hk i hi)]
    rw [heq]
    simp
    positivity
  let X := ∑ i ∈ s, p i * pass D ((u i ++ v i) ++ w i)
  let Y := ∑ i ∈ s, p i * pass D (u i ++ v i)
  let S := fun P => ∑ i ∈ s, p i * signError D.b (2*t) D P (u i) (v i) (w i)
  let C : ℝ := Fintype.card (Finset (Tokens D.ν))
  have hc : 0 < C := by unfold C; positivity
  let n := m + 2*t
  have heq : (∑ P, S P) =
      multiplier D n * (X - Y * fill D.b (D.card-m) (2*t)) := by
    unfold S X Y
    rw [sum_comm, sum_mul,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum,sign_average D hb (hu i hi) (hv i hi) (hw i hi) (hm i hi) (hk i hi)]
    unfold n
    ring
  have hsum : |∑ P, S P| ≤ C*ε := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,nsmul_eq_mul,card_univ] using
      (sum_le_sum (s := univ) (fun P _ => mix P))
  have hmul : 0 < multiplier D n := by unfold multiplier; positivity
  rw [heq, abs_mul, abs_of_pos hmul] at hsum
  have hraw : |X - Y * Exterior.mass (D.card-m) D.b (2*t)| ≤ (2:ℝ)^n * 16 * (ε/4) := by
    apply (mul_le_mul_iff_right₀ hmul).mp
    refine hsum.trans_eq ?_
    unfold C multiplier
    field_simp; ring
  refine (Exterior.ratio_step (s := D.card) (k := m) (t := 2*t) (δ := ε/4)
    hb (by omega) hraw).trans ?_
  have h₁ : (4:ℝ)*4^n ≤ 20^n := by
    calc
      (4:ℝ)*4^n ≤ 5^n*4^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (4:ℝ) ≤ 5) (le_self_pow₀ (by norm_num) (show n ≠ 0 by unfold n; omega))
      _ = _ := by rw [← mul_pow]; norm_num
  unfold n at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ hε]

end Niceness.C3
