import AuxDense

/-!
# Linear window reduction with independent slopes and intercepts

Nuisance windows can have different slopes at the same intercept, or
different intercepts at the same slope. No divisibility conditions
are imposed on those windows. This specialization of the shift laws
and stages is adapted from Niceness C3 Dense.lean, copyright (c) 2026
Dan Stoyell, MIT license as reproduced in LICENSE-upstream.txt.
-/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {M D K R S H : ℕ} {τ : ℝ}

def nuisance (l : List WindowAD) (z : ℤ) := (l.map fun w => w.val z).prod

def debit (R H : ℕ) (τ : ℝ) : List WindowAD → ℕ → ℝ
  | [], _ => 0
  | b::l,n => (2:ℝ)^l.length*(4*((H:ℝ)+((cutsAD (b) τ R 0).card+2*(n:ℝ)))/R)
      +2*debit R H τ l (n+H)

theorem debit_nonneg (R H : ℕ) (τ : ℝ) (l : List WindowAD) (n : ℕ) :
    0 ≤ debit R H τ l n := by
  induction l generalizing n with
  | nil => exact le_rfl
  | cons b l ih => rw [debit];exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (ih _))

variable [NeZero K] [NeZero M] {X : ℤ}

theorem build (R : ℕ) (hd : M=K*D) (sp : 256≤S) (hp : 0<H)
    (tp : 0<τ) (tu : τ≤1) (ku : (K:ℝ)≤8*S^3*τ) (l : List WindowAD)
    (h : ∀ b ∈ l, possibleAH K S H τ (X/M) (b)) :
    ∃ (st : List (StageAE R)) (q : List (LinkAE (ZMod K))),
      st.length=l.length ∧ st.map StageAE.law=q.map LinkAE.p ∧
      costAE q ≤ (16/τ)^l.length ∧
      (∀ p ∈ q, ∀ t ∈ p.p.support,
        nearAE (cyclicAE M).d (slopeAF M X t) (embedAF hd (p.label t)) ⌊τ/(16*K)*M⌋₊) ∧
      (∀ f z, fullAE f st z = nuisance l z*f z) ∧
      ∀ n, billAF st n = debit R H τ l n := by
  induction l with
  | nil =>
    refine ⟨[],[],?_⟩
    simp [costAE,fullAE,nuisance,billAF,debit]
  | cons b l ih =>
    obtain ⟨st,q,len,law,cost,near,val,bill⟩ := ih (fun e he => h e (by simp [he]))
    obtain ⟨wp,wu,β,eq,test⟩ := h b (by simp)
    obtain ⟨p,r,u⟩ := section14AF tp tu wp sp hp ku wu test
    let g := stageAF R r (b) eq
    refine ⟨g::st,p::q,by simp [len],?_,?_,?_,?_,?_⟩
    · rw [List.map_cons,List.map_cons,law];rfl
    · rw [List.length_cons,pow_succ']
      exact mul_le_mul u cost (cost_posAE _) (by positivity)
    · intro e he t ht
      rcases List.mem_cons.mp he with rfl|he
      · obtain ⟨m,hm,hz⟩ := near_linkAF r hd t ht
        exact ⟨m,hm.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Nat.cast_nonneg _))),hz⟩
      exact near e he t ht
    · intro f z
      simp only [fullAE,val,show g.val = (b).val from stage_valAF _ r _ eq]
      simp [nuisance,mul_assoc]
    · intro n
      rw [billAF,debit,bill,len,show g.H=H from rfl]
      unfold g
      rw [stage_feeAF,show ((b).width:ℝ)*(τ/(b).width)=τ by field_simp]


variable {f : ZMod K → ℂ}

def row (M : ℕ) [NeZero M] (l : List WindowAD) (X Y : ℤ) (f : ZMod K → ℂ) (p q r t : ℝ) (z : ℤ) :=
  nuisance l z*targetAH M X Y f p q r t z

omit [NeZero K] in
theorem row_cap (hf : boundedAE f) (l : List WindowAD) (X Y : ℤ) (p q r t : ℝ) :
    unitAE (row M l X Y f p q r t) := by
  intro z
  have u : ‖nuisance l z‖ ≤ 1 := by
    induction l with
    | nil => simp [nuisance]
    | cons b l ih =>
      simp only [nuisance,List.map_cons,List.prod_cons,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((b).cap _)).trans ih
  rw [row,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) u).trans
  rw [targetAH,orbitAE,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (twin_capAH hf p q _)).trans (twin_capAH hf t r _)


theorem point {X Y : ℤ} {E : ℝ} (rp : 0<R) (hd : M=K*D) (sp : 256≤S) (hp : 0<H)
    (tp : 0<τ) (tu : τ≤1) (ku : (K:ℝ)≤8*S^3*τ) (l : List WindowAD) (hl : l≠[])
    (h : ∀ b ∈ l, possibleAH K S H τ (X/M) (b))
    (he : 0≤E) (disc : discAE R (slopeAF M X) (slopeAF M Y) (cyclicAE M) (cyclicAE M) E)
    (hf : boundedAE f) (p q r t : ℝ) :
    magAE R (row M l X Y f p q r t)^(2^l.length) ≤
      √((16/τ)^l.length)*mainAH hd f l.length p q + integrationAH l.length K τ E +
      debit R H τ l 0 := by
  obtain ⟨st,u,len,law,cost,near,val,bill⟩ := build R hd sp hp tp tu ku l h
  have ne : st≠[] := by intro e;rw [e,List.length_nil] at len;exact hl (List.length_eq_zero_iff.mp len.symm)
  have z := section13AF rp st ne u law (embedAF hd) _ _ _ _ he disc
    (twin_capAH hf p q) (twin_capAH hf t r) near 0 0
  have e : fullAE (targetAH M X Y f p q r t) st = row M l X Y f p q r t :=
    funext fun z => val _ z
  unfold targetAH at e
  rw [e,len,bill] at z
  refine z.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt cost) (main_posAH hd f _ _ _)) ?_) le_rfl)
  have v := twin_varAH (M:=M) hf p q
  have w := twin_varAH (M:=M) hf t r
  have pos : 0 ≤ varAE (1:ZMod M) (twinsAG f t r) := by rw [var_expandAE];positivity
  change lossAE _ (varAE (1:ZMod M) _) (varAE (1:ZMod M) _) _ +
    2^l.length*((l.length:ℝ)*(2*((⌊τ/(16*K)*M⌋₊:ℝ)*varAE (1:ZMod M) (twinsAG f p q))/
      Fintype.card (ZMod M))) ≤ _
  unfold integrationAH
  apply add_le_add
  · unfold lossAE;gcongr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (align_costAH K M tp)
  gcongr


end Niceness.Audit.Upper
