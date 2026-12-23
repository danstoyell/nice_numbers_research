import ChooseBlocks
import Bands
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Real

theorem aux_choice {τ : ℝ} (ht : 0 < τ) (ht1 : τ ≤ 1) :
    ∃ (δ κ : ℝ) (m : ℕ), 0 < δ ∧ δ ≤ 1/2 ∧ 4*sqrt δ + 16*δ ≤ τ^2 ∧
      1 ≤ δ * (m+1:ℕ) ∧ 0 < κ ∧ 20000*κ ≤ 1 ∧ 16*((m:ℝ)+1)*κ ≤ δ := by
  let a := τ^2/32
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/32 := by unfold a; nlinarith
  let δ := a^2
  have hd : 0 < δ := by unfold δ; positivity
  let m := ⌈1/δ⌉₊
  have hm : 1 ≤ δ * (m+1:ℕ) := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (Nat.le_ceil _).trans (by push_cast; linarith)
  let κ := min (1/20000) (δ/(16*((m:ℝ)+1)))
  refine ⟨δ,κ,m,hd,?_,?_,hm,by unfold κ; positivity,?_,?_⟩
  · unfold δ; nlinarith
  · unfold δ
    rw [sqrt_sq ha.le]
    have : τ^2 = a*32 := by unfold a; ring
    nlinarith
  · have : κ ≤ 1/20000 := min_le_left _ _
    linarith
  · rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 16*((m:ℝ)+1))]
    exact min_le_right _ _

variable {b n m ℓ : ℕ} {p : Params} {κ δ : ℝ}

theorem exterior_small (h0 : 0 ≤ p.η) (hη : p.η ≤ κ/12) (hκ : 0 < κ)
    (hf : b ∈ powTwoFamily) (hn : n ∈ A b) :
    (exteriorSize p b:ℝ) ≤ κ*b := by
  have hw := legal_bands hf hn
  dsimp only at hw
  have hlen : (rootLen b:ℝ) ≤ b := by exact_mod_cast (by omega : rootLen b ≤ b)
  have hg : (guard p b:ℝ) ≤ 3*p.η*(rootLen b:ℝ) := Nat.floor_le (by positivity)
  rw [exteriorSize,Nat.cast_mul,Nat.cast_ofNat]
  have hle := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) (rootLen b))
  linarith [mul_le_mul_of_nonneg_left hlen hκ.le]

theorem mix_room (hf : b ∈ powTwoFamily) (hn : n ∈ A b)
    (he : (exteriorSize p b:ℝ) ≤ κ*b) (hc : 20000*κ ≤ 1)
    (hm : 16*((m:ℝ)+1)*κ ≤ δ)
    (hb : 4 ≤ κ*b) (hl : (ℓ:ℝ) ≤ κ*b) {K : ℕ} (hk : (K:ℝ) ≤ κ*b+1) :
    1000*(exteriorSize p b + (4*ℓ+2*K)+4) ≤ b ∧
    (exteriorSize p b:ℝ) + ((m+1)*(4*ℓ+2*K):ℕ) + 4 ≤ δ*b ∧
    b ≤ 10*width p b n 2 ∧ b ≤ 10*width p b n 3 := by
  have hu : 1000*(exteriorSize p b + (4*ℓ+2*K)+4) ≤ b := by
    have h := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) b)
    exact_mod_cast (show 1000*((exteriorSize p b:ℝ) + (4*ℓ+2*K)+4) ≤ b by linarith)
  have hw := legal_bands hf hn
  dsimp only at hw
  refine ⟨hu,?_,?_⟩
  · push_cast
    have haux : 4*(ℓ:ℝ)+2*K ≤ 8*(κ*b) := by linarith
    have hu' := mul_le_mul_of_nonneg_left haux (by positivity : 0 ≤ (m:ℝ)+1)
    have hm' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) b)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (by linarith : 0 ≤ κ*b)]
  · unfold exteriorSize at hu
    unfold width
    omega

end Niceness.Audit.Joint.Perm
