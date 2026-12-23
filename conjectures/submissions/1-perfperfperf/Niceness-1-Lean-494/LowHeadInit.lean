import LowBand

/-!
# High lists in a single arithmetic progression

The legal bands and the leading-curve transfer now use the token tests.
At fixed depth we apply the leading-digit union bound to a set containing
the changed labels and all the labels deleted by a low assignment.
-/

noncomputable section
namespace Niceness.Audit.Low
open Finset Completion C3 Exterior
open scoped Classical

private theorem short_mass {b s n : ℕ} (hb : 0 < b)
    (hs : s ≤ b) (hs' : b ≤ s+2304) (hn : n ≤ s) :
    mass s b n ≤ 1 ∧ (b:ℝ) * (1 - mass s b n) ≤ (n:ℝ)*(2304+n) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    obtain ⟨hu,hl⟩ := ih (by omega)
    have hp := mass_pos (s := s) hb (show n ≤ s by omega)
    have hstep : (b:ℝ) * mass s b (n+1) =
        ((s:ℝ)-n) * mass s b n := by
      rw [mass_add]
      simp only [mass, Nat.descFactorial_one, pow_one,Nat.cast_sub (show n ≤ s by omega)]
      field_simp
    have hbs := Nat.cast_le (α := ℝ) |>.mpr hs
    have hbs' : (b:ℝ) ≤ s+2304 := by exact_mod_cast hs'
    constructor
    · apply (mul_le_mul_iff_right₀ (by positivity : 0 < (b:ℝ))).mp
      rw [hstep]
      exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n]) hu hp.le (by positivity)
    · push_cast
      have h : ((b:ℝ) - s+n) * mass s b n ≤ 2304+n :=
        (mul_le_of_le_one_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) hu).trans
          (by linarith)
      linarith only [hl,h,hstep,Nat.cast_nonneg (α := ℝ) n]

theorem large_base {b s : ℕ} (he : b=2^s) (hs : 120000 ≤ s) :
    2^130 ≤ b := by rw [he]; exact Nat.pow_le_pow_right (by decide) (by omega)

variable (B : LegalBand) {s d g : ℕ}
private theorem bad_heads (he : B.b=2^s) (hs : 120000 ≤ s)
    (hc : B.step=B.b-1) (hf : B.CompleteBand) (hl : d+13 ≤ B.L) (hd : d ≤ 3840)
    {F : Finset ℕ} (hF : F.card ≤ 2308) :
    (((B.indices.filter fun i => ¬headOK B.b (range (2*d)) F (B.slots d) (B.root i)).card):ℝ)
      ≤ B.indices.card / (300:ℝ) := by
  have hb := B.hb
  have hpos := B.card_pos
  have hu : (0:ℝ) < B.step := by exact_mod_cast B.hs
  have hmu : 0 < B.spanUnits := by unfold LegalBand.spanUnits; positivity
  have hnu : 0 < B.spanRoots := by unfold LegalBand.spanRoots; positivity
  have hbr : (2:ℝ)^130 ≤ B.b := by exact_mod_cast large_base he hs
  have hr : 1/(B.b:ℝ) ≤ (1/10000000000000:ℝ)^3 :=
    (one_div_le_one_div_of_le (by positivity) hbr).trans (by norm_num)
  have cap : ∀ i ∈ B.indices, (B.root i:ℝ) ≤ B.spanRoots := by
    intro i hi
    unfold LegalBand.spanRoots LegalBand.spanUnits
    exact_mod_cast B.root_cap he (by omega) (by omega) hc hf i hi
  have h := B.ready he hs hc hf hl
  refine (Progression.head_start B B.indices (range (2*d)) F (B.slots d)
    (by omega : 0 < B.b) hnu hmu rfl (by norm_num : (0:ℝ)<1/10000000000000)
    (by norm_num) hr cap h.1 h.2).trans ?_
  rw [card_range,LegalBand.spanUnits]
  have hd' : ((2*d:ℕ):ℝ) ≤ 7680 := by exact_mod_cast (show 2*d ≤ 7680 by omega)
  have hf' : (F.card:ℝ) ≤ 2308 := by exact_mod_cast hF
  calc
    _ ≤ 7680 * ((2308:ℝ)+7680) * (45 * (1/10000000000000) * (8 * B.indices.card)) := by
      gcongr
    _ ≤ _ := by linarith only [hpos]

private theorem head_initial {μ : Fin B.b → ℕ}
    (hμ : D μ ≤ 4) (hsize : size μ ≤ B.b) (hsize' : B.b ≤ size μ + 2304)
    {F : Finset ℕ} (hF : F.card ≤ 2308) (hμ' : ∀ i : Fin B.b, i.val ∉ F → μ i = 1)
    (he : B.b=2^s) (hs : 120000 ≤ s) (hc : B.step=B.b-1) (hf : B.CompleteBand)
    (hl : d+13 ≤ B.L) (hd : d ≤ 3840) :
    |4 * B.law ⟨B.b,μ,hμ,hsize⟩ d - B.indices.card| ≤ B.indices.card / (50:ℝ) := by
  let W := fun i => B.heads d 0 0 i
  let M := ∑ i ∈ B.indices, weight μ (W i)
  let m := mass (size μ) B.b (2*d)
  let N : ℝ := B.indices.card
  let P := fun i => headOK B.b (range (2*d)) F (B.slots d) (B.root i)
  have hN : 0 < N := B.card_pos
  have hb := large_base he hs
  have hgood (i : ℕ) (hi : P i) : good F (W i) := by
    unfold W
    rw [B.slot_layout]
    constructor
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha c hc' h
      exact hi.2 (mem_range.mpr (List.mem_range.mp ha)) (mem_range.mpr (List.mem_range.mp hc')) h
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact hi.1 a (mem_range.mpr (List.mem_range.mp ha))
  have hM : |M - N| ≤ N/100 := by
    have hsum : M-N = ∑ i ∈ B.indices, (weight μ (W i)-1) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    rw [hsum]
    have hbound (i : ℕ) (_ : i ∈ B.indices) :
        |weight μ (W i)-1| ≤ 3*(if ¬P i then (1:ℝ) else 0) := by
      by_cases hp : P i
      · simp [hp,weight_good hμ' (hgood _ hp)]
      · rw [ite_eq_left hp,mul_one,abs_le]
        have hw := weight_bounds hμ (W i)
        constructor <;> linarith
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans ?_)
    rw [← mul_sum,sum_boole]
    have hh : ((B.indices.filter (fun i => ¬P i)).card:ℝ) ≤ N/300 :=
      bad_heads B he hs hc hf hl hd hF
    linarith only [hh]
  have hm : m ≤ 1 ∧ 999/1000 ≤ m := by
    have h := short_mass (by omega : 0 < B.b) hsize hsize' (show 2*d ≤ size μ by omega)
    have h₁ : 1000 * (((2*d:ℕ):ℝ)*(2304 + (↑(2*d:ℕ):ℝ))) ≤ B.b := by
      exact_mod_cast (show 1000*((2*d)*(2304+2*d)) ≤ B.b from
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show 2*d ≤ 7680 by omega)
        (show 2304+2*d ≤ 9984 by omega))).trans (le_trans (by decide) hb))
    refine ⟨h.1,?_⟩
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (B.b:ℝ))).mp
    unfold m
    linarith only [h.2,h₁]
  have heq : 4 * B.law ⟨B.b,μ,hμ,hsize⟩ d = M/m := by
    change 4 * ((∑ i ∈ B.indices, weight μ (W i) / 4)/m) = M/m
    rw [← sum_div,← mul_div_assoc,mul_div_cancel₀ _ (by norm_num)]
  rw [heq]
  change |M/m-N| ≤ N/50
  have hp : 0 < m := by linarith only [hm.2]
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  rw [abs_le] at hM
  constructor <;> linarith only [hM.1,hM.2,hN,
    mul_le_mul_of_nonneg_left hm.1 hN.le,mul_le_mul_of_nonneg_left hm.2 hN.le]

/-- A complete class, including all its integer rounding and boundary terms. -/
theorem head_band {μ : Fin B.b → ℕ}
    (hμ : D μ ≤ 4) (hsize : size μ ≤ B.b) (hsize' : B.b ≤ size μ + 2304)
    {F : Finset ℕ} (hF : F.card ≤ 2308) (hμ' : ∀ i : Fin B.b, i.val ∉ F → μ i = 1)
    (he : B.b=2^s) (hs : 120000 ≤ s) (hc : B.step=B.b-1) (hf : B.CompleteBand)
    (hg : 3840 ≤ g) (hL : 2*g ≤ B.L) (hroom : 8*g ≤ B.b) :
    |(∑ i ∈ B.indices, weight μ (B.heads g 0 0 i)) / mass (size μ) B.b (2*g) -
      B.indices.card| ≤ B.indices.card / (20:ℝ) := by
  let D : Bag := ⟨B.b,μ,hμ,hsize⟩
  have hb := large_base he hs
  have hgap : 24*g ≤ s*(B.L-g-2) := by
    have h := Nat.mul_le_mul_right (B.L-g-2) hs
    omega
  obtain ⟨i,_,hi,hdiff⟩ := B.leading_transfer (A := 2) (T := 3840) he (by omega)
    le_rfl hg (by omega) hgap (D := D) rfl (by change B.b ≤ 2*(size μ-2*g); omega)
  have hstart : |4 * B.law D i - B.indices.card| ≤ B.indices.card / (50:ℝ) :=
    head_initial B hμ hsize hsize' hF hμ' he hs hc hf (by omega) hi
  have hv : 4 * (B.volume / (B.b:ℝ)^2) ≤ B.indices.card / (100:ℝ) := by
    have hu : (0:ℝ) < B.step := by exact_mod_cast B.hs
    have hs' : (3200:ℝ) ≤ B.step := by exact_mod_cast (show 3200 ≤ B.step by omega)
    have hbr : (0:ℝ) < B.b := by positivity
    have heq : (B.b:ℝ)^B.L / (B.b:ℝ)^2 = (B.b:ℝ)^(B.L-2) := by
      rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ B.L)]
    have h := (B.span_bounds he hs hc hf (by omega)).2.2.2
    rw [LegalBand.volume,div_right_comm,heq,← mul_div_assoc,div_le_iff₀ hu]
    unfold LegalBand.spanUnits at h
    linarith only [h,mul_le_mul_of_nonneg_left hs' B.card_pos.le]
  have heq : (∑ i ∈ B.indices, weight μ (B.heads g 0 0 i)) / mass (size μ) B.b (2*g) =
      4 * B.law D g := by
    change _ = 4 * ((∑ i ∈ B.indices, weight μ (B.heads g 0 0 i) / 4) / _)
    rw [← sum_div,← mul_div_assoc,mul_div_cancel₀ _ (by norm_num)]
    rfl
  rw [heq]
  refine (abs_sub_le _ (4 * B.law D i) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hdiff,hv,hstart,B.card_pos]

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.head_band
