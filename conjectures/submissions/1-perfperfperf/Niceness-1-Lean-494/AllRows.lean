import Removal
/-!
# Removing many rows of a product
Each current-row function may depend arbitrarily on all later variables.
The only input other than boundedness is approximation by vector cubics
on the common support, uniformly for each term of each row.
-/
noncomputable section
namespace Niceness.Audit.Row
open Pivot Elimination Finset
open scoped BigOperators ComplexConjugate
variable {V W H U : Type} [NormedAddCommGroup V] [DecidableEq V]
    [AddCommGroup W] [AddCommGroup H] [Fintype H] [Fintype U] [Nonempty U]

def Aux (H : Type) : ℕ → Type
  | 0 => Unit
  | r+1 => Aux H r × H

instance auxFinite : (r : ℕ) → Fintype (Aux H r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 => @instFintypeProd (Aux H r) H (auxFinite r) _

instance auxNonempty : (r : ℕ) → Nonempty (Aux H r)
  | 0 => ⟨()⟩
  | r+1 => ⟨((auxNonempty r).some, (0:H))⟩

variable (ι : W →+ V) (π : W →+ H)
def Stack (δ : ℝ) (S : Set ℤ) (d : ℕ) (F : Unit → ℤ → ℂ) :
    (r : ℕ) → (Aux H r → ℤ → ℂ) → Prop
  | 0, G => G = F ∧ Mask F S
  | r+1, G => ∃ (l : RowList V W H (Aux H r)) (Y : Aux H r → ℤ → ℂ),
      (family l).card ≤ 2^d ∧ Valid ι S δ l ∧ Stack δ S d F r Y ∧
      ∀ (b : Aux H r) (a : H) z, G (b,a) z = val π l z b a * Y b z

variable {d r : ℕ} {S : Set ℤ} {δ : ℝ} {F : Unit → ℤ → ℂ} {G : Aux H r → ℤ → ℂ}

omit [Fintype H] in
theorem stack_mask (hg : Stack ι π δ S d F r G) : Mask G S := by
  induction r with
  | zero =>
    rw [Stack] at hg
    exact hg.1.symm ▸ hg.2
  | succ r ih =>
    rw [Stack] at hg
    obtain ⟨l,Y,_,_,hy,he⟩ := hg
    have hY := ih hy
    constructor
    · intro x z
      change Aux H r × H at x
      obtain ⟨b,a⟩ := x
      rw [he, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (small_val π _ _ _ _)).trans (hY.1 _ _)
    intro x z hz
    change Aux H r × H at x
    obtain ⟨b,a⟩ := x
    rw [he, hY.2 b z hz, mul_zero]

omit [AddCommGroup H] [Fintype H] [AddCommGroup W] in
theorem copy_card {B : Type} (l : RowList V W H B) (u v : ℤ) :
    (family (copy l u v)).card ≤ 2 * (family l).card := by
  apply le_trans _ (duplicate_card_le (family l) u v)
  apply card_le_card
  intro q hq
  obtain ⟨i,hi,rfl⟩ := (mem_family _ _).mp hq
  simp only [copy, List.mem_append, List.mem_map] at hi
  rcases hi with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact mem_union_left _ (mem_image.mpr ⟨j.q,(mem_family _ _).mpr ⟨j,hj,rfl⟩,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨j.q,(mem_family _ _).mpr ⟨j,hj,rfl⟩,rfl⟩)

omit [Fintype H] in
theorem stack_deriv (hg : Stack ι π δ S d F r G) (u v : ℤ) :
    Stack ι π δ (both S u v) (d+1) (deriv F u v) r (deriv G u v) := by
  induction r with
  | zero =>
    rw [Stack] at hg ⊢
    exact ⟨by rw [hg.1]; rfl, hg.2.deriv_mask u v⟩
  | succ r ih =>
    rw [Stack] at hg ⊢
    obtain ⟨l,Y,hn,hv,hy,he⟩ := hg
    refine ⟨copy l u v, deriv Y u v, ?_, valid_copy ι hv u v, ih hy, ?_⟩
    · rw [pow_succ']; exact (copy_card l u v).trans (Nat.mul_le_mul_left 2 hn)
    intro b a z
    simp only [deriv, he, val_copy, map_mul]
    ring

variable {R M : ℕ} {h : U → ℤ}

omit [Nonempty U] in
/-- A bound available after k translations propagates back through exactly
k directions without any branch-dependent choices of shift law. -/
theorem propagate (R M : ℕ) (h : U → ℤ) (k j : ℕ)
    (hs : Stack ι π δ S d F r G)
    (hp : ∀ {S' : Set ℤ} {F' : Unit → ℤ → ℂ} {G' : Aux H r → ℤ → ℂ},
      Stack ι π δ S' (d+k) F' r G' → envelope R M h 0 G' ≤ envelope R M h j F') :
    envelope R M h k G ≤ envelope R M h (j+k) F := by
  induction k generalizing S d F G with
  | zero => exact hp hs
  | succ k ih =>
    simp only [envelope]
    apply Real.sqrt_le_sqrt
    apply add_le_add_left
    apply expect_le_expect
    intro u _
    apply expect_le_expect
    intro v _
    apply ih (stack_deriv ι π hs (h u) (h v))
    rw [show d+1+k=d+(k+1) by omega]
    exact hp

theorem iterate_stack (hl : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hd : 0 ≤ δ) (i : ℕ) (hs : Stack ι π δ S (Depth.totalDirections i) F r G)
    (ht : 2 ^ Depth.totalDirections (i+r) * δ < 1) :
    envelope R M h 0 G ≤
      envelope R M h (Depth.totalDirections (i+r) - Depth.totalDirections i) F := by
  induction r generalizing i S F with
  | zero =>
    rw [Stack] at hs
    obtain ⟨rfl,_⟩ := hs
    rw [Nat.add_zero, Nat.sub_self]
    exact le_rfl
  | succ r ih =>
    rw [Stack] at hs
    obtain ⟨l,Y,hn,hv,hy,he⟩ := hs
    let D := Depth.totalDirections i
    let k := Depth.perRow (2^D)
    have hmono : Monotone Depth.totalDirections := monotone_nat_of_le_succ
      (fun n => by rw [Depth.totalDirections]; exact Nat.le_add_right _ _)
    have hnxt : Depth.totalDirections (i+1) = D+k := by rw [Depth.totalDirections]
    have hsuf := hmono (show i+1 ≤ i+(r+1) by omega)
    rw [hnxt] at hsuf
    have hk : 2^k * δ < 1 := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (by omega)) hd).trans_lt ht
    have hm : envelope R M h 0 G = ‖mean π R l Y‖ := by
      rw [envelope, mean]
      apply congrArg norm
      change (𝔼 a : Aux H r × H, 𝔼 z : Fin R, G a z.val) = _
      apply expect_congr rfl
      rintro ⟨b,a⟩ _
      simp only [he]
    rw [hm]
    apply (remove_row ι π hl hR hh hn hv (stack_mask ι π hy) hd hk).trans
    have hx : Depth.totalDirections (i+(r+1)) - Depth.totalDirections i =
        Depth.totalDirections (i+1+r) - Depth.totalDirections (i+1) + k := by
      rw [show i+1+r = i+(r+1) by omega, hnxt]
      change _ - D = _ - (D+k) + k
      omega
    rw [hx]
    apply propagate ι π R M h k _ hy
    intro S' F' G' h'
    apply ih (i+1)
    · rw [hnxt]
      exact h'
    · rw [show i+1+r = i+(r+1) by omega]
      exact ht

/-- For every admissible product of r rows, the resulting bound involves
only the original mask F and exactly D(r) independent shift pairs. -/
theorem remove_all_rows (hl : ∀ w, ‖ι w‖ < 1 → w = 0)
    (hR : 0 < R) (hh : ∀ u, |h u| ≤ (M : ℤ))
    (hs : Stack ι π (1/2^(Depth.totalDirections r+3)) S 0 F r G) :
    ‖𝔼 a, 𝔼 z : Fin R, G a z.val‖ ≤ envelope R M h (Depth.totalDirections r) F := by
  have ht := cutoff_small (r := r) (d := Depth.totalDirections r) le_rfl
  rw [mul_comm] at ht
  have hb := iterate_stack ι π hl hR hh (by positivity) 0 hs (by rwa [zero_add])
  rw [zero_add, show Depth.totalDirections 0 = 0 from rfl, Nat.sub_zero, envelope] at hb
  exact hb

end Niceness.Audit.Row
