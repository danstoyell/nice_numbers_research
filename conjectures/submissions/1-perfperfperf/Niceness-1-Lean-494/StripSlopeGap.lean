import StripBlock
import StripSlopeDetect
import PairedSlopeScale

/-! Nested dyadic denominators force exact cancellation of the leading test. -/
noncomputable section
namespace Niceness.Audit.StripSlope
open Finset UpperSlope JointHeight Weyl
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {X Y : ℝ} {P T D j : ℕ} {a s : ℤ}

structure Size (X Y : ℝ) (P T : ℕ) : Prop where
  large : 1000 ≤ X
  pp : 0<P
  low : X^500*P ≤ T
  high : T*X^500 ≤ Y*P

theorem Size.xb (z : Size X Y P T) : 100≤X := by linarith [z.large]
theorem Size.xp (z : Size X Y P T) : 0<X := by linarith [z.large]
theorem Size.tp (z : Size X Y P T) : 0<T :=
  Nat.cast_pos.mp ((mul_pos (pow_pos z.xp _) (Nat.cast_pos.mpr z.pp)).trans_le z.low)
theorem Size.yp (z : Size X Y P T) : 0<Y :=
  pos_of_mul_pos_left ((mul_pos (Nat.cast_pos.mpr z.tp) (pow_pos z.xp _)).trans_le z.high)
    (Nat.cast_nonneg _)

/-- The target term has magnitude between X^500/Y and X^-326. Detection
forces the nuisance term into the same range. Its denominator is nested with
P, so an integer close to the sum must be zero. The gap between unequal
nested fractions then forces exact cancellation. -/
theorem Size.force (z : Size X Y P T) (jp : 0<j) (ju : j≤6)
    (dp : 0<D) (pd : P ∣ D ∨ D ∣ P) (td : T ∣ D ∨ D ∣ T)
    (an : a≠0) (au : |(a:ℝ)| ≤ X^10) (su : |(s:ℝ)| ≤ X^10)
    (h : Detected X Y (j*(P:ℝ)*(a/(T:ℝ)+s/D))) :
    a/(T:ℝ)+s/D=0 := by
  obtain ⟨q,qp,qu,k,hk⟩ := h
  have xp := z.xp
  have pp := z.pp
  have tp := z.tp
  have yp := z.yp
  have aq := qu.trans (grow z.xb (by decide : 150≤163))
  let u := (q*(j:ℝ)*P)*(a/(T:ℝ))
  let m : ℤ := q*j*s
  let v := (m:ℝ)*P/D
  have ve : v=(q*(j:ℝ)*P)*(s/(D:ℝ)) := by unfold v m;push_cast;ring
  have mu : |(m:ℝ)| ≤ X^174 := PairedSlope.scaled z.xb aq su ju
  have ueq : |u|=|((q*j*a:ℤ):ℝ)| *P/T := by
    rw [show u=((q*j*a:ℤ):ℝ)*P/T by unfold u;push_cast;ring,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
  have lo : X^500 ≤ |u| *Y := by
    have nz : ((q*j*a:ℤ):ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by positivity : (q:ℤ)*j≠0) an
    rw [ueq,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (X^500),mul_assoc,mul_comm (P:ℝ)]
    exact z.high.trans (le_mul_of_one_le_left (by positivity) (integer_bound nz))
  have hi : |u| *X^326 ≤ 1 := by
    rw [ueq,div_mul_eq_mul_div,div_le_one (by positivity),mul_right_comm]
    apply le_trans _ z.low
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (PairedSlope.scaled z.xb aq au ju)
      (by positivity : 0≤X^326)).trans_eq (by rw [← pow_add])
  rw [show q*(j*(P:ℝ)*(a/(T:ℝ)+s/D)) = u+v by rw [ve];unfold u;ring] at hk
  have far : (1+X^10)* |u+v-k| < |u| := by
    apply lt_of_mul_lt_mul_right _ yp.le
    apply lt_of_lt_of_le _ lo
    rw [mul_assoc]
    have h := (le_div_iff₀ yp).mp hk
    apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h)
    linarith only [bigpower z.xb (by decide : 1≤10),absorb z.xb
      (by norm_num : (3:ℝ)≤100) (by decide : 10<500)]
  have vp : v-k≠0 := by
    intro e
    rw [add_sub_assoc,e,add_zero] at far
    exact far.not_ge (le_mul_of_one_le_left (abs_nonneg _) (by linarith [pow_pos xp 10]))
  have tiny : (1+|(m:ℝ)|)* |v-k| < 1 := by
    have a : |v-k| ≤ 2* |u| := by
      have e := abs_sub (u+v-k) u
      rw [show u+v-k-u=v-k by ring] at e
      have g : |u+v-k| ≤ |u| :=
        (le_mul_of_one_le_left (abs_nonneg _) (by linarith [pow_pos xp 10])).trans far.le
      linarith only [e,g]
    have v : (1+|(m:ℝ)|)*2 < X^326 := by
      linarith only [mu,bigpower z.xb (by decide : 1≤174),absorb z.xb
        (by norm_num : (5:ℝ)≤100) (by decide : 174<326)]
    have up : 0 < |u| := lt_of_le_of_lt (by positivity) far
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left a (by positivity : 0≤1+|(m:ℝ)|))
    rw [← mul_assoc];exact (mul_lt_mul_of_pos_right v up).trans_le (by rwa [mul_comm])
  have ke := no_wrap pd pp dp vp tiny
  rw [ke,sub_zero] at far
  by_contra ne
  apply far.not_ge
  rw [ve]
  unfold u
  rw [← mul_add,abs_mul,abs_mul (q*(j:ℝ)*P),mul_left_comm (1+X^10)]
  exact mul_le_mul_of_nonneg_left (ratio_gap td tp dp au su ne) (abs_nonneg _)

theorem Size.alone (z : Size X Y P T) (pt : P∣T) (jp : 0<j) (ju : j≤6)
    (an : a≠0) (au : |(a:ℝ)| ≤ X^10) : ¬Detected X Y (j*(P:ℝ)*(a/(T:ℝ))) := by
  intro h
  have hz : |((0:ℤ):ℝ)|≤X^10 := by simp;positivity
  have eq := z.force jp ju z.tp (Or.inl pt) (Or.inl (dvd_refl T)) an au hz
  simp only [Int.cast_zero,zero_div,add_zero] at eq
  have tp := z.tp
  exact div_ne_zero (by exact_mod_cast an) (by positivity : (T:ℝ) ≠ 0) (eq h)

end Niceness.Audit.StripSlope

/-! The target coefficient can only cancel a same-degree nuisance. -/
namespace Niceness.Audit.StripSlope
open Finset UpperSlope JointHeight Weyl
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 700000

variable {X : ℝ} {P T D j l N : ℕ} {a s : ℤ}

structure Target (X : ℝ) (N P T j : ℕ) : Prop extends Size X ((N:ℝ)^(j-1)) P T where
  kind : j=2 ∨ j=3
  length : X^500 ≤ N
  pt : P ∣ T

def beta (j P T x : ℕ) : ℝ := Strip.numerator j P x/T

def exempt (T D j l : ℕ) (a s : ℤ) : Prop := j=l ∧ (a:ℝ)/T+s/D=0

def f (P T D j l : ℕ) (a s : ℤ) (x : ℕ) :=
  a*beta j P T x + s*beta l P D x

/-- The square contributes a linear coefficient and the cube a quadratic
coefficient. Detecting both separately rules out cancellation across degrees. -/
theorem Target.only (z : Target X N P T j) (alt : l=2 ∨ l=3)
    (dp : 0<D) (pd : P∣D) (td : T∣D ∨ D∣T)
    (an : a≠0) (au : |(a:ℝ)| ≤ X^10) (su : |(s:ℝ)| ≤ X^10)
    (hd : (N:ℝ) ≤ X^8*(Bad X N (f P T D j l a s)).card) :
    exempt T D j l a s := by
  have det (A B : ℝ)
      (e : ∀ i : ℕ, f P T D j l a s i = quadratic A B 0 i) :=
    detect (a:=A) (c:=B) z.large z.length (S:=Bad X N (f P T D j l a s))
      (filter_subset _ _) (fun _ hi => by rw [← e];exact (mem_filter.mp hi).2) hd
  have m := z.toSize
  rcases z.kind with rfl|rfl <;> rcases alt with rfl|rfl
  · norm_num at m
    have t := det 0 ((2:ℕ)*(P:ℝ)*(a/(T:ℝ)+s/D))
      (by intro i;unfold f beta Strip.numerator quadratic;norm_num;ring)
    exact ⟨rfl,m.force (by decide : 0<2) (by decide) dp (Or.inl pd) td an au su t.2⟩
  · norm_num at m
    have t := det (3*(P:ℝ)*(s/(D:ℝ))) ((2:ℕ)*(P:ℝ)*(a/(T:ℝ)))
      (by intro i;unfold f beta Strip.numerator quadratic;norm_num;ring)
    exact False.elim (m.alone z.pt (by decide : 0<2) (by decide) an au t.2)
  · norm_num at m
    have t := det ((3:ℕ)*(P:ℝ)*(a/(T:ℝ))) (2*(P:ℝ)*(s/(D:ℝ)))
      (by intro i;unfold f beta Strip.numerator quadratic;norm_num;ring)
    exact False.elim (m.alone z.pt (by decide : 0<3) (by decide) an au t.1)
  norm_num at m
  have t := det ((3:ℕ)*(P:ℝ)*(a/(T:ℝ)+s/D)) 0
    (by intro i;unfold f beta Strip.numerator quadratic;norm_num;ring)
  exact ⟨rfl,m.force (by decide : 0<3) (by decide) dp (Or.inl pd) td an au su t.1⟩

open AuxNiceness.C3.Cost.Mid
variable {S H K W x : ℕ}

def Safe (X : ℝ) (S P T D j l x : ℕ) :=
  ∀ a s : ℤ, (a,s) ∈ Box S →
    ¬(¬exempt T D j l a s ∧ NearInteger (f P T D j l a s x) (2/X^300))

/-- There are at most 9 S^20 frequency pairs. Each nonexempt pair
loses at most N/X^8 rows. Here S^5 = X, giving a total loss of 9 N/X^4. -/
theorem Target.bound (z : Target X N P T j) (alt : l=2 ∨ l=3)
    (dp : 0<D) (pd : P∣D) (td : T∣D ∨ D∣T)
    (sl : 100 ≤ (S:ℝ)) (sx : (S:ℝ) ≤ X) (eq : (S:ℝ)^5=X) :
    (((range N).filter fun x => ¬Safe X S P T D j l x).card:ℝ) ≤ 9*N/X^4 := by
  let F := fun (r : ℤ × ℤ) (x : ℕ) => ¬exempt T D j l r.1 r.2 ∧
      NearInteger (f P T D j l r.1 r.2 x) (2/X^300)
  have xp := z.xp
  have test : ∀ r ∈ Box S, (((range N).filter (F r)).card:ℝ) ≤ N/X^8 := by
    rintro ⟨a,s⟩ h
    obtain ⟨an,au,su⟩ := in_box.mp h
    by_cases ok : exempt T D j l a s
    · have e : (range N).filter (F (a,s)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun i hi => ((mem_filter.mp hi).2).1 ok
      rw [e,card_empty,Nat.cast_zero]
      positivity
    apply le_trans (b:=(↑(Bad X N (f P T D j l a s)).card:ℝ))
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hf.2⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    by_contra! e
    have grow := pow_le_pow_left₀ (Nat.cast_nonneg _) sx 10
    exact ok (z.only alt dp pd td an (au.trans grow) (su.trans grow) e.le)
  have e : (((Box S).biUnion fun r => (range N).filter (F r)).card:ℝ)
      ≤ (Box S).card*((N:ℝ)/X^8) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum test
  have pu : (S:ℝ)^20=X^4 := by rw [← eq,← pow_mul]
  apply le_trans _ (e.trans ((mul_le_mul_of_nonneg_right (box_card sl)
    (show 0 ≤ (N:ℝ)/X^8 by positivity)).trans_eq (by rw [pu];field_simp)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,t⟩ := mem_filter.mp hi
  unfold Safe at t
  push Not at t
  obtain ⟨a,s,hr,hh⟩ := t
  exact mem_biUnion.mpr ⟨(a,s),hr,mem_filter.mpr ⟨hi,hh⟩⟩

theorem Safe.modes (reg : Safe X S P T D j l x)
    (sp : 0<S) (xp : 0<X) (enough : 3*X^300*S^20 ≤ H)
    (ex : ℤ → ℤ → Prop) (he : ∀ a s, exempt T D j l a s → ex a s) :
    modesAF H S (beta j P T x) (beta l P D x) ex := by
  intro a r an au ru neg
  have hb := in_box.mpr ⟨an,integer_size (le_refl (S:ℝ)) au,integer_size (le_refl (S:ℝ)) ru⟩
  have nd : ¬NearInteger (f P T D j l a r x) (2/X^300) :=
    fun z => reg a r hb ⟨fun e => neg (he a r e),z⟩
  exact (direction xp nd H).trans ((le_div_iff₀ (by positivity)).mpr enough)

theorem Safe.alternatives (reg : Safe X S P T D j l x)
    (tp : 0<T) (dp : 0<D) (sep : j=l →
      (∃ e : ℕ, K∣e ∧ T=D*e) ∨ (∃ e : ℕ, W ≤ e ∧ D=T*e))
    (sp : 0<S) (xp : 0<X) (enough : 3*X^300*S^20 ≤ H) :
    alternativesAF H S K W (beta j P T x) (beta l P D x) := by
  by_cases h : j=l
  · subst l
    rcases sep rfl with ⟨d,dk,rfl⟩|⟨d,dw,rfl⟩
    · have dd := Nat.pos_of_mul_pos_left tp
      right;left;refine ⟨d,dk,reg.modes sp xp enough _ ?_⟩
      rintro a s ⟨_,hr⟩
      rw [Nat.cast_mul] at hr
      field_simp at hr
      have e : (a:ℝ)+(d:ℝ)*s=0 := by linarith only [hr]
      exact_mod_cast e
    have dd := Nat.pos_of_mul_pos_left dp
    right;right;refine ⟨d,dw,?_,reg.modes sp xp enough _ ?_⟩
    · refine ⟨0,?_⟩
      unfold beta
      rw [Nat.cast_mul,Int.cast_zero,add_zero]
      field_simp
    rintro a s ⟨_,hr⟩
    rw [Nat.cast_mul] at hr
    field_simp at hr
    have e : (d:ℝ)*a+(s:ℝ)=0 := by linarith only [hr]
    exact_mod_cast e
  exact Or.inl (reg.modes sp xp enough _ (fun _ _ e => h e.1))

theorem no_exempt (tp : 0<T) (an : a≠0) : ¬exempt T D j l a 0 := by
  rintro ⟨_,e⟩
  rw [Int.cast_zero,zero_div,add_zero] at e
  exact div_ne_zero (by exact_mod_cast an) (by positivity : (T:ℝ) ≠ 0) e

theorem Safe.target (reg : Safe X S P T D j l x)
    (tp : 0<T) (sp : 0<S) (xp : 0<X) (enough : 3*X^300*S^20 ≤ H) :
    modesAF H S (beta j P T x) 0 (fun _ _ => False) := by
  intro a r an au _ _
  have hr := reg.modes sp xp enough (exempt T D j l) (fun _ _ e => e) a 0 an au (Nat.zero_le _) (no_exempt tp an)
  simpa using hr

theorem Safe.direct (reg : Safe X S P T D j l x) (tp : 0<T) (xp : 0<X)
    (d : ℕ) (dp : 0<d) (du : (d:ℝ) ≤ (S:ℝ)^10) (R : ℕ) :
    dirAC R (d*beta j P T x) ≤ 3*X^300 := by
  have hb : ((d:ℤ),0) ∈ Box S := by
    apply in_box.mpr
    refine ⟨by positivity,by simpa using du,by simp⟩
  have nd : ¬NearInteger (f P T D j l d 0 x) (2/X^300) :=
    fun e => reg _ _ hb ⟨no_exempt tp (by positivity),e⟩
  simp only [f,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero] at nd
  exact direction xp nd R

end Niceness.Audit.StripSlope
