import UpperSlopeTests

/-! Uniform union bounds and geometric sums outside the exceptional set. -/
namespace Niceness.Audit.UpperSlope
open Finset JointHeight Weyl
open Niceness.C3 (turnZ)
open scoped Classical
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

variable {X x : ℝ} {P Q T K W : ℕ} {β : ℕ → ℝ}

def Box (X : ℝ) :=
  let A := Icc (-⌊X^10⌋) ⌊X^10⌋
  (A ×ˢ A).filter fun r => r.1 ≠ 0

theorem in_box {a s : ℤ} : (a,s) ∈ Box X ↔ a ≠ 0 ∧ |(a:ℝ)| ≤ X^10 ∧ |(s:ℝ)| ≤ X^10 := by
  have e (z : ℤ) : z ∈ Icc (-⌊X^10⌋) ⌊X^10⌋ ↔ |(z:ℝ)| ≤ X^10 := by
    rw [mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]
  simp only [Box,mem_filter,mem_product,e]
  tauto

theorem box_card (hx : 100 ≤ X) : ((Box X).card:ℝ) ≤ 9*X^20 := by
  have xp : 0 < X := by linarith
  let A := Icc (-⌊X^10⌋) ⌊X^10⌋
  have h : (A.card:ℝ) ≤ 3*X^10 := by
    have h0 : 0 ≤ ⌊X^10⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold A
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith only [Int.floor_le (X^10),bigpower hx (by decide : 1≤10)]
  apply (Nat.cast_le.mpr (show (Box X).card ≤ (A ×ˢ A).card from
    card_le_card (filter_subset _ _))).trans
  rw [card_product,Nat.cast_mul,← sq]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by ring)

theorem count_all {ι : Type} (I : Finset ι) (F : ι → ℕ → Prop)
    {E : ℝ} (h : ∀ i ∈ I, (((range T).filter (F i)).card:ℝ) ≤ E) :
    (((range T).filter (fun n => ∃ i ∈ I, F i n)).card:ℝ) ≤ I.card*E := by
  have hs : (range T).filter (fun n => ∃ i ∈ I, F i n) ⊆
      I.biUnion (fun i => (range T).filter (F i)) := by
    intro n hn
    obtain ⟨ha,i,hi,hp⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hp⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]

def Regular (X : ℝ) (K W : ℕ) (α β : ℝ) :=
  ∀ a s : ℤ, (a,s) ∈ Box X → ¬ Fail X K W α β a s

def Plain (X α β : ℝ) :=
  ∀ a s : ℤ, (a,s) ∈ Box X → ¬ NearInteger (a*α+s*β) (2/X^300)

theorem box_bound (w : Window X P Q T) (F : ℤ → ℤ → ℕ → Prop)
    (h : ∀ a s, (a,s) ∈ Box X → (((range T).filter (F a s)).card:ℝ) ≤ T/X^22) :
    (((range T).filter (fun i => ¬∀ a s, (a,s) ∈ Box X → ¬ F a s i)).card:ℝ) ≤ 9*T/X^2 := by
  have xp := w.xp
  have e := count_all (T:=T) (Box X) (fun r => F r.1 r.2)
    (fun r hr => h r.1 r.2 hr)
  apply le_trans _ (e.trans ((mul_le_mul_of_nonneg_right (box_card w.base)
    (show 0 ≤ (T:ℝ)/X^22 by positivity)).trans_eq (by field_simp)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,t⟩ := mem_filter.mp hi
  push Not at t
  obtain ⟨a,s,hr,hh⟩ := t
  exact mem_filter.mpr ⟨hi,(a,s),hr,hh⟩

theorem regular_bound (w : Window X P Q T) (hβ : Nuisance P Q K W x β) :
    (((range T).filter (fun i => ¬Regular X K W (cube P Q x i) (β i))).card:ℝ) ≤ 9*T/X^2 := by
  apply box_bound w (fun a s i => Fail X K W (cube P Q x i) (β i) a s)
  intro a s h
  obtain ⟨ap,ha,hs⟩ := in_box.mp h
  exact test_bound w hβ ap ha hs

theorem plain_bound (w : Window X P Q T) (x y : ℝ) :
    (((range T).filter (fun i => ¬Plain X (cube P Q x i) y)).card:ℝ) ≤ 9*T/X^2 := by
  apply box_bound w (fun a s i => NearInteger (a*cube P Q x i+s*y) (2/X^300))
  intro a s h
  obtain ⟨ap,ha,_⟩ := in_box.mp h
  simpa only [Bad,test,zero_mul,zero_add] using affine_test (x:=x) w ap ha s 0 y

theorem family_bound {ι : Type} (w : Window X P Q T) (I : Finset ι)
    (β : ι → ℕ → ℝ) (W : ι → ℕ)
    (hβ : ∀ i ∈ I, Nuisance P Q K (W i) x (β i)) :
    (((range T).filter (fun n => ∃ i ∈ I,
      ¬ Regular X K (W i) (cube P Q x n) (β i n))).card:ℝ) ≤ I.card * (9*T/X^2) :=
by
  let E := fun i => (range T).filter (fun n => ¬Regular X K (W i) (cube P Q x n) (β i n))
  have hs : (range T).filter (fun n => ∃ i ∈ I,
      ¬ Regular X K (W i) (cube P Q x n) (β i n)) ⊆ I.biUnion E := by
    intro n hn
    obtain ⟨ha,i,hi,hp⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hp⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  have hu (i : ι) (hi : i ∈ I) : ((E i).card:ℝ) ≤ 9*T/X^2 := regular_bound w (hβ i hi)
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul]

theorem direction (hx : 0 < X) {z : ℝ} (h : ¬ NearInteger z (2/X^300)) (H : ℕ) :
    ‖∑ i ∈ range H, turnZ (i*z)‖ ≤ 3*X^300 := by
  unfold NearInteger at h
  push Not at h
  have e := separated (by positivity) (fun p => (h p).le) H 0
  simp only [add_zero,mul_comm z] at e
  apply e.trans
  rw [div_div_eq_mul_div]
  linarith [pow_pos hx 300]

end
end Niceness.Audit.UpperSlope
