import Row
import Interval
/-!
# A quantitative one-row theorem
The output envelope contains just the initial outside function F,
its ordinary multiplicative differences and the endpoint errors.
It is independent of every pivot, support, and term in the row.
-/
noncomputable section
namespace Niceness.Audit.Row
open Pivot Elimination Finset
open scoped BigOperators ComplexConjugate
variable {V W H B U : Type*} [NormedAddCommGroup V] [AddCommGroup W] [AddCommGroup H]
  [Fintype H] [Fintype B] [Nonempty B] [Fintype U] [Nonempty U]
variable (ι : W →+ V) (π : W →+ H)
variable {S : Set ℤ} {δ : ℝ} {p : Triple V} {c : ℤ → W}
  {l : RowList V W H B} {F : B → ℤ → ℂ} {R M : ℕ} {h : U → ℤ}

def Mask (F : B → ℤ → ℂ) (S : Set ℤ) : Prop :=
  (∀ b z, ‖F b z‖ ≤ 1) ∧ (∀ b z, z ∉ S → F b z = 0)

def deriv (F : B → ℤ → ℂ) (u v : ℤ) : B → ℤ → ℂ :=
  fun b z => F b (z+u) * conj (F b (z+v))

omit [Fintype B] [Nonempty B] in
theorem Mask.deriv_mask (hf : Mask F S) (u v : ℤ) : Mask (deriv F u v) (both S u v) := by
  constructor
  · intro b z
    simp only [deriv, norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.1 _ _)).trans (hf.1 _ _)
  intro b z hz
  by_cases hx : z+u ∈ S
  · have hy : z+v ∉ S := fun hy => hz ⟨hx,hy⟩
    simp [deriv, hf.2 _ _ hy]
  · simp [deriv, hf.2 _ _ hx]

def mean (R : ℕ) (l : RowList V W H B) (F : B → ℤ → ℂ) : ℂ :=
  𝔼 a : B × H, 𝔼 z : Fin R, val π l z.val a.1 a.2 * F a.1 z.val

private theorem pair_avg {X Y : Type*} [Fintype X] [Fintype Y] (g : X × Y → ℂ) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 y, g (x, y) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset X) (univ : Finset Y) g

omit [Nonempty B] in
theorem mean_offset (R : ℕ) (l : RowList V W H B) (F : B → ℤ → ℂ) (p : Triple V) (c : ℤ → W) :
    mean π R l F = mean π R (l.map (offset p c)) F := by
  simp only [mean, pair_avg]
  apply expect_congr rfl
  intro b _
  rw [expect_comm, expect_comm (univ : Finset H) (univ : Finset (Fin R))]
  apply expect_congr rfl
  intro z _
  symm
  apply Fintype.expect_equiv (Equiv.subRight (π (c z.val)))
  intro a
  exact congrArg (· * F b z.val) (val_offset π p c l (z.val : ℤ) b a).symm

variable [DecidableEq V]

def next (l : RowList V W H B) (p : Triple V) (c : ℤ → W) (u v : ℤ) :=
  copy (live (l.map (offset p c))) u v

theorem one_step (hg : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hv : Valid ι S δ l) (ha : Fits ι S δ p c) (hd : 2*δ < 1)
    (hf : Mask F S) (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ)) :
    ‖mean π R l F‖^2 ≤
      (𝔼 u, 𝔼 v, ‖mean π R (next l p c (h u) (h v)) (deriv F (h u) (h v))‖) +
        4 * (M:ℝ) / R := by
  let L := l.map (offset p c)
  obtain ⟨C,hC,he⟩ := Row.split ι π hg (valid_offset ι hv ha) hd
  let Y (a : B × H) (z : ℤ) := val π (live L) z a.1 a.2 * F a.1 z
  have hy (a : B × H) (z : ℤ) : ‖Y a z‖ ≤ 1 := by
    unfold Y
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (small_val π _ _ _ _)).trans (hf.1 _ _)
  have hmain : mean π R l F = 𝔼 a : B × H, C a.1 a.2 * 𝔼 z : Fin R, Y a z.val := by
    rw [mean_offset π R l F p c, mean]
    apply expect_congr rfl
    intro a _
    rw [mul_expect]
    apply expect_congr rfl
    intro z _
    by_cases hz : (z.val : ℤ) ∈ S
    · rw [he _ hz, mul_assoc]
    · simp [Y, hf.2 a.1 _ hz]
  rw [hmain]
  apply (Interval.cauchy_interval R M hR h hh (fun a : B × H => C a.1 a.2) Y
    (fun a => hC _ _) hy).trans
  apply le_of_eq
  apply congrArg (· + (4 * (M:ℝ) / R))
  apply expect_congr rfl
  intro u _
  apply expect_congr rfl
  intro v _
  apply congrArg norm
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro z _
  simp only [Y, next, val_copy, deriv, map_mul, L]
  ring

def envelope (R M : ℕ) (h : U → ℤ) : ℕ → (B → ℤ → ℂ) → ℝ
  | 0, F => ‖𝔼 b, 𝔼 z : Fin R, F b z.val‖
  | k+1, F => Real.sqrt ((𝔼 u, 𝔼 v, envelope R M h k (deriv F (h u) (h v))) + 4 * (M:ℝ) / R)

def Budget (T : Finset (Triple V)) (k : ℕ) : Prop :=
  (∀ q ∈ T, 0 < degree q) ∧ ∀ A m, Run T A m → m ≤ k

omit [AddCommGroup H] [Fintype H] [Fintype B] [Nonempty B] in
theorem select_pivot {k : ℕ} (hv : Valid ι S δ l) (hd : 0 ≤ δ)
    (hb : Budget (family l) (k+1)) :
    ∃ p c, Fits ι S δ p c ∧ ∀ u v, Budget (family (next l p c u v)) k := by
  by_cases ht : (family l).Nonempty
  · obtain ⟨p,hp⟩ := exists_minimal ht hb.1
    obtain ⟨i,hi,he⟩ := (mem_family _ _).mp hp.1
    refine ⟨p,i.a,he ▸ hv i hi,?_⟩
    intro u v
    have hsub := copy_subset l p i.a u v
    refine ⟨positive_after_step hsub, ?_⟩
    intro T m hr
    exact Nat.le_of_succ_le_succ (hb.2 _ _ (Run.more hp hsub hr))
  · refine ⟨0, fun _ => 0, ?_, ?_⟩
    · intro x _ y _
      simpa [eval] using hd
    intro u v
    have hsub := copy_subset l 0 (fun _ => 0) u v
    have he : family (next l 0 (fun _ => 0) u v) = ∅ := by
      rw [not_nonempty_iff_eq_empty.mp ht] at hsub
      simpa [step, next] using hsub
    rw [he]
    refine ⟨by simp,?_⟩
    intro T m hr
    cases hr with
    | stop => omega
    | more hp _ _ => exact (notMem_empty _ hp.1).elim

omit [AddCommGroup W] [AddCommGroup H] [Fintype H] [Fintype B] [Nonempty B] in
theorem nil_of_budget (hb : Budget (family l) 0) : l = [] := by
  by_contra hl
  have ht : (family l).Nonempty := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hl
    exact ⟨_, (mem_family _ _).mpr ⟨i, hi, rfl⟩⟩
  obtain ⟨p,hp⟩ := exists_minimal ht hb.1
  have := hb.2 _ _ (run_extend (Run.stop _) hp 0 0)
  omega

private theorem remove_step (hg : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hv : Valid ι S δ l) (ha : Fits ι S δ p c)
    (hf : Mask F S) (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    {k : ℕ} (hd : 2*δ < 1)
    (ih : ∀ u v, ‖mean π R (next l p c (h u) (h v)) (deriv F (h u) (h v))‖ ≤
      envelope R M h k (deriv F (h u) (h v))) :
    ‖mean π R l F‖ ≤ envelope R M h (k+1) F := by
  rw [envelope]
  apply Real.le_sqrt_of_sq_le
  apply (one_step ι π hg hv ha hd hf hR hh).trans
  exact add_le_add_left (expect_le_expect fun u _ =>
    expect_le_expect fun v _ => ih u v) _

theorem remove_pivots (hg : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (k : ℕ) (hb : Budget (family l) k) (hv : Valid ι S δ l) (hf : Mask F S)
    (hd : 0 ≤ δ) (ht : 2^k * δ < 1) :
    ‖mean π R l F‖ ≤ envelope R M h k F := by
  induction k generalizing l S δ F with
  | zero =>
    rw [nil_of_budget hb]
    simp [mean, pair_avg, val, envelope]
  | succ k ih =>
    obtain ⟨p,c,ha,hb'⟩ := select_pivot ι hv hd hb
    have ht' : 2^k * (2*δ) < 1 := by rwa [← mul_assoc, ← pow_succ]
    have hx : 2 * δ < 1 :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_lt ht'
    apply remove_step ι π hg hv ha hf hR hh hx
    intro u v
    exact ih (hb' _ _) (valid_copy ι (valid_live ι (valid_offset ι hv ha)) _ _)
      (hf.deriv_mask _ _) (by positivity) ht'

/-- Quantitative elimination of all factors in one row. The number of
directions depends only on the number of distinct coefficient triples.
There is no premise about later shift choices or any per-step cancellation. -/
theorem remove_row (hg : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    {n : ℕ} (hn : (family l).card ≤ n) (hv : Valid ι S δ l) (hf : Mask F S)
    (hd : 0 ≤ δ) (ht : 2 ^ (Depth.perRow n) * δ < 1) :
    ‖mean π R l F‖ ≤ envelope R M h (Depth.perRow n) F := by
  let k := (Depth.uniform (2*n)).choose
  have he : Depth.perRow n = k+1 := Nat.add_comm 1 k
  rw [he] at ht ⊢
  have ht' : 2^k * (2*δ) < 1 := by rwa [← mul_assoc, ← pow_succ]
  have hx : 2 * δ < 1 :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_lt ht'
  have ha : Fits ι S δ 0 (fun _ => 0) := by
    intro x _ y _
    simpa [eval] using hd
  apply remove_step ι π hg hv ha hf hR hh hx
  intro u v
  have hs := copy_subset l 0 (fun _ => 0) (h u) (h v)
  have hb : Budget (family (next l 0 (fun _ => 0) (h u) (h v))) k := by
    refine ⟨positive_after_step hs, ?_⟩
    intro T m hr
    have hb' := uniform_depth hn hs hr
    rw [he] at hb'
    omega
  exact remove_pivots ι π hg hR hh k hb
    (valid_copy ι (valid_live ι (valid_offset ι hv ha)) _ _) (hf.deriv_mask _ _)
    (by positivity) ht'

end Niceness.Audit.Row
