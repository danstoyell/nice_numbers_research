import StripBlock

/-! # Linearization modulo the word width -/
noncomputable section
namespace Niceness.Audit.Strip.Block
open Finset AuxNiceness.C3.Cost.Mid
open scoped Classical

variable {w : Block} {P R N x z : ℕ} {τ : ℝ}

theorem close (h : w.Valid N P R) (ps : P*R ≤ N) (hx : x < N) (hz : z < R)
    (ht : 1/(R:ℝ) ≤ τ) :
    ∃ q : ℤ, |w.actual P x z - w.linear P x z - w.width*(q:ℝ)| ≤ τ := by
  rcases h.loc with lo|hi
  · obtain ⟨q,e⟩ := exact_low h lo x z
    exact ⟨q,by rw [e,abs_zero]; exact le_trans (by positivity) ht⟩
  refine ⟨0,le_trans ?_ ht⟩
  have rp := h.place.rp
  have dp := h.place.dp
  have c : (4:ℝ) ≤ R := by exact_mod_cast (show 4 ≤ R by linarith [h.place.large])
  have pz : (P:ℝ)*z ≤ P*R := by gcongr
  rw [Int.cast_zero,mul_zero,sub_zero,linear_eq h.wp,actual,←sub_div,abs_div,Nat.abs_cast,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rcases h.place.kind with hd|hd
  · rw [hd] at hi ⊢
    simp only [Nat.sub_self,pow_zero,one_mul] at hi
    norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
    rw [show ((x:ℝ)+P*z)^2-(2*x*P*z + (x:ℝ)^2) = (P*z:ℝ)^2 by ring,
      abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pz 2)
      (Nat.cast_nonneg R)).trans
    rw [mul_pow,mul_assoc,← pow_succ]
    exact_mod_cast (Nat.mul_le_mul_left (P^2) (Nat.pow_le_pow_right rp
      (by decide : 2+1 ≤ 4))).trans hi
  · rw [hd] at hi ⊢
    norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat] at hi ⊢
    rw [show ((x:ℝ)+P*z)^3-(3*(x:ℝ)^2*P*z + (x:ℝ)^3) =
      (3*x+P*z:ℝ)*(P*z:ℝ)^2 by ring,abs_of_nonneg (by positivity)]
    have he : (3*x+P*z:ℝ) ≤ N*R := by
      have h1 : (P:ℝ)*R ≤ N := by exact_mod_cast ps
      have h2 : (x:ℝ) ≤ N := by exact_mod_cast hx.le
      linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) N)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul he (pow_le_pow_left₀ (by positivity) pz 2) (by positivity) (by positivity))
      (Nat.cast_nonneg R)).trans (le_trans (le_of_eq (by ring))
      (by exact_mod_cast hi : (N:ℝ)*P^2*R^4 ≤ w.start))

theorem edge (h : w.Valid N P R) (ps : P*R ≤ N) (hx : x < N) (hz : z < R)
    (ht : 1/(R:ℝ) ≤ τ) (e : edgeAD τ (w.linear P x z)) :
    edgeAD (2*τ) (w.actual P x z) := by
  obtain ⟨q,hq⟩ := close h ps hx hz ht
  obtain ⟨p,hp⟩ := e
  refine ⟨p+w.width*q,?_⟩
  push_cast
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith

theorem stable (h : w.Valid N P R) (ps : P*R ≤ N) (hx : x < N) (hz : z < R)
    (ht : 1/(R:ℝ) ≤ τ) (e : ¬ edgeAD τ (w.linear P x z)) :
    w.digit (x+P*(z:ℤ)) = (w.win P x).val z := by
  obtain ⟨q,hq⟩ := close h ps hx hz ht
  have eq := stableAD (W:=w.width) hq e
  have he : w.actual P x z = ((((x:ℤ)+P*z)^w.degree:ℤ):ℝ)/w.start := by
    unfold actual; push_cast; rfl
  rw [he,floorAD,Int.floor_div_natCast,Int.floor_intCast] at eq
  unfold digit WindowAD.val
  rw [Int.cast_natCast]
  exact congrArg w.weight eq

end Niceness.Audit.Strip.Block
