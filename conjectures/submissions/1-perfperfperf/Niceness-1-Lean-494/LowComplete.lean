import LowHeadInit

/-!
# The exterior estimate for the actual sieve

All constants are absolute. At every permitted base 2^s with s ≥ 120000
and every legal guard of length at least 3840, the relative error in
the total injection count is at most one fifth.
-/
noncomputable section
namespace Niceness.Audit.Low
open Finset Completion C3 Exterior
variable {b s g a : ℕ}

private theorem len_range (hb : 2 ≤ b) {n t : ℕ} (ht : 0 < t) :
    len b n = t ↔ b^(t-1) ≤ n ∧ n < b^t := by
  constructor
  · intro h
    have hn : n ≠ 0 := by
      intro he
      simp [he,len] at h
      omega
    have h' := lt_pow_len hb n
    rw [h] at h'
    rw [len_eq_log hb hn] at h
    exact ⟨by rw [← h,Nat.add_sub_cancel]; exact Nat.pow_log_le_self b hn,h'⟩
  · rintro ⟨hl,hr⟩
    have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
    have h : n < b^(t-1+1) := by rwa [Nat.sub_add_cancel ht]
    rw [len_eq_log hb hn.ne',Nat.log_eq_of_pow_le_of_lt_pow hl h,Nat.sub_add_cancel ht]

private theorem same_lengths (hf : b ∈ powTwoFamily) {x y : ℕ} (hx : x ∈ A b) (hy : y ∈ A b) :
    len b (x^2) = len b (y^2) ∧ len b (x^3) = len b (y^3) := by
  have h₁ := Joint.legal_bands hf hx
  have h₂ := Joint.legal_bands hf hy
  dsimp only at h₁ h₂
  omega

private theorem band_lengths (B : LegalBand) (hc : B.CompleteBand) (hl : 2 ≤ B.L)
    (j : ℕ) :
    j ∈ B.indices ↔ len B.b ((B.root j)^2) = B.s₂ ∧ len B.b ((B.root j)^3) = B.s₃ := by
  have h₂ := B.h₂'
  have h₃ := B.h₃'
  rw [hc, len_range B.hb (by omega : 0 < B.s₂), len_range B.hb (by omega : 0 < B.s₃)]
  simp only [fitsPowers,and_assoc]

def roots (b a : ℕ) := (A b).filter fun n => n%(b-1)=a

private theorem band_roots (B : LegalBand) (hf : B.b ∈ powTwoFamily)
    (hc : B.CompleteBand) (hl : 2 ≤ B.L) (hstep : B.step = B.b-1)
    {x : ℕ} (hx : x ∈ roots B.b B.off) (h₂ : B.s₂ = len B.b (x^2))
    (h₃ : B.s₃ = len B.b (x^3)) :
    B.indices.image B.root = roots B.b B.off := by
  obtain ⟨hx,hmod⟩ := mem_filter.mp hx
  have ⟨hlen,hres⟩ := (mem_sieveRoots B.hb (by decide : 0 < 2+3)).mp hx
  ext n
  constructor
  · intro hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have h : B.root j % (B.b-1) = B.off := by
      rw [LegalBand.root,← hstep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt B.ho]
    refine mem_filter.mpr ⟨(mem_sieveRoots B.hb (by decide)).mpr ⟨?_,?_⟩,h⟩
    · obtain ⟨hs,ht⟩ := (band_lengths B hc hl j).mp hj
      rw [hs,ht,h₂,h₃]
      exact hlen
    · have he : Nat.ModEq (B.b-1) (B.root j) x := h.trans hmod.symm
      exact ((he.pow 2).add (he.pow 3)).trans hres
  · intro hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    let j := n/(B.b-1)
    have he : B.root j = n := by
      unfold LegalBand.root j
      rw [hstep,← h,Nat.mod_add_div]
    refine mem_image.mpr ⟨j,(band_lengths B hc hl j).mpr ?_,he⟩
    rw [he,h₂,h₃]
    exact same_lengths hf hn hx

private theorem single_class (B : LegalBand) (hf : B.b ∈ powTwoFamily)
    (hc : B.CompleteBand) (hl : 2 ≤ B.L) (hstep : B.step = B.b-1)
    {x : ℕ} (hx : x ∈ roots B.b B.off) (h₂ : B.s₂ = len B.b (x^2))
    (h₃ : B.s₃ = len B.b (x^3))
    {μ : Fin B.b → ℕ} (hμ : D μ ≤ 4) (hsize : size μ ≤ B.b) (hsize' : B.b ≤ size μ + 2304)
    {F : Finset ℕ} (hF : F.card ≤ 2308) (hμ' : ∀ i : Fin B.b, i.val ∉ F → μ i = 1)
    (he : B.b=2^s) (hs : 120000 ≤ s) (hg : 3840 ≤ g) (hL : 2*g ≤ B.L) (hroom : 8*g ≤ B.b) :
    |(∑ n ∈ roots B.b B.off, weight μ (heads B.b g n)) / mass (size μ) B.b (2*g) -
      (roots B.b B.off).card| ≤ (roots B.b B.off).card / (20:ℝ) := by
  have hinj : Function.Injective B.root := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left B.hs (Nat.add_left_cancel h)
  have hhead (i : ℕ) (hi : i ∈ B.indices) : heads B.b g (B.root i) = B.heads g 0 0 i := by
    obtain ⟨ha,hb⟩ := (band_lengths B hc hl i).mp hi
    rw [heads,headPair,ha,hb]
    rfl
  rw [← band_roots B hf hc hl hstep hx h₂ h₃,card_image_of_injective _ hinj,sum_image hinj.injOn,
    sum_congr rfl (fun i hi => congrArg (weight μ) (hhead i hi))]
  exact head_band B hμ hsize hsize' hF hμ' he hs hstep hc hg hL hroom

theorem class_estimate (hf : b ∈ powTwoFamily)
    {μ : Fin b → ℕ} (hμ : D μ ≤ 4) (hsize : size μ ≤ b) (hsize' : b ≤ size μ + 2304)
    {F : Finset ℕ} (hF : F.card ≤ 2308) (hμ' : ∀ i : Fin b, i.val ∉ F → μ i = 1)
    (he : b=2^s) (hs : 120000 ≤ s) (hg : 3840 ≤ g) (hL : 2*g ≤ rootLen b)
    (hroom : 8*g ≤ b) (ha : a < b-1) :
    |(∑ n ∈ roots b a, weight μ (heads b g n)) / mass (size μ) b (2*g) -
      (roots b a).card| ≤ (roots b a).card / (20:ℝ) := by
  by_cases h : (roots b a).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx' := (mem_filter.mp hx).1
    have hl := Joint.legal_bands hf hx'
    dsimp only at hl
    obtain ⟨B,hb,hl',h₂,h₃,hstep,hoff,hc⟩ :=
      build_band (L := rootLen b) (t := len b (x^2)) (u := len b (x^3))
        he (by omega) (by omega) ha (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    subst hb hoff
    exact single_class B hf hc (by omega) hstep hx h₂ h₃ hμ hsize hsize' hF hμ'
      he hs hg (by omega) hroom
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem high_law (hf : b ∈ powTwoFamily) (he : b=2^s) (hs : 120000 ≤ s)
    (hg : 3840 ≤ g) (hL : 2*g ≤ rootLen b) (hroom : 8*g ≤ b) (t : Joint.Target b) :
    HighLaw g 1152 t := by
  intro μ hμ hμsize
  have hb := large_base he hs
  have heven : Even b := by rw [he]; exact even_two.pow_of_ne_zero (by omega)
  have hsize := Joint.inventory_sum heven t
  have hμsize' : size μ ≤ b := (sum_le_sum (fun i _ => hμ i)).trans_eq hsize
  have hμD : D μ ≤ 4 := (D_mono hμ).trans (inventory_bound t)
  let E := univ.filter (fun i : Fin b => μ i ≠ Joint.inventory b t i)
  have he₁ : size μ + E.card ≤ b := by
    rw [size, show E.card = ∑ i : Fin b, if μ i ≠ Joint.inventory b t i then 1 else 0 by
      rw [sum_boole]; rfl, ← sum_add_distrib]
    refine le_trans ?_ hsize.le
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact Nat.succ_le_of_lt (lt_of_le_of_ne (hμ i) h)
    · exact hμ i
  let F := changed t ∪ E.image Fin.val
  have hF : F.card ≤ 2308 := by
    apply (card_union_le _ _).trans
    have ho := card_image_le (s := E) (f := Fin.val)
    have := changed_card t
    omega
  have hμ' : ∀ i : Fin b, i.val ∉ F → μ i = 1 := by
    intro i hi
    have h₁ : i.val ∉ changed t := fun h => hi (mem_union_left _ h)
    have h₂ : μ i = Joint.inventory b t i := by
      by_contra! h
      exact hi (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
    exact h₂.trans (unchanged t _ h₁)
  have hmap : ∀ n ∈ A b, n%(b-1) ∈ range (b-1) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  have hsum : ((A b).card:ℝ) = ∑ a ∈ range (b-1), ((roots b a).card:ℝ) := by
    have hh := sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
    simpa only [roots,sum_const,nsmul_eq_mul,mul_one] using hh.symm
  unfold high
  rw [← sum_fiberwise_of_maps_to hmap,hsum,sum_div,sum_div,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a ha =>
    class_estimate hf hμD hμsize' hμsize hF hμ' he hs hg hL hroom (mem_range.mp ha)))

theorem exterior_bound {p : Joint.Params} (h₀ : 0 ≤ p.η) (h₁ : p.η ≤ 1/20)
    (hf : b ∈ powTwoFamily) (hs : 120000 ≤ s) (he : b = 2^s)
    (hcut : 3840 ≤ Joint.guard p b) (t : Joint.Target b) :
    5 * |(∑ n ∈ A b, Joint.assignments p b n t) -
      Joint.expectedInjections b (Joint.exteriorSize p b)| ≤
      Joint.expectedInjections b (Joint.exteriorSize p b) := by
  have hb := large_base he hs
  obtain ⟨hr,hl⟩ := guard_room h₀ h₁ (by omega : 512 ≤ b)
  exact exterior h₀ h₁ hf (by omega) he (by omega)
    (high_law hf he hs hcut (by omega) hr t)
private theorem exponent_cutoff {n : ℕ} (h : 2^n ≤ b) (he : b = 2^s) : n ≤ s := by
  by_contra! h'
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h').not_ge (h.trans_eq he)

/-- For a fixed positive guard density the two lower cutoffs are automatic. -/
theorem eventual_exterior {p : Joint.Params} (h₀ : 0 < p.η) (h₁ : p.η ≤ 1/20) :
    ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → ∀ t : Joint.Target b,
      5 * |(∑ n ∈ A b, Joint.assignments p b n t) -
        Joint.expectedInjections b (Joint.exteriorSize p b)| ≤
        Joint.expectedInjections b (Joint.exteriorSize p b) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3840 / (3*p.η))
  refine ⟨max (2^120000) (5*K), ?_⟩
  intro b hf hb t
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
  obtain ⟨s,_,_,he⟩ := id hf
  have hs : 120000 ≤ s := exponent_cutoff hb₁ he
  clear hb hb₁
  have hkl : K ≤ rootLen b := by unfold rootLen; omega
  have hcut : 3840 ≤ Joint.guard p b := by
    apply Nat.le_floor
    have h' := (div_lt_iff₀ (by positivity : 0 < 3*p.η)).mp hK
    rw [mul_comm] at h'
    exact le_trans (by exact_mod_cast h'.le : ((3840:ℕ):ℝ) ≤ 3*p.η*K)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) (by positivity))
  exact exterior_bound h₀.le h₁ hf hs he hcut t

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.exterior_bound
#print axioms Niceness.Audit.Low.eventual_exterior
