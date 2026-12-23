import WeightedRows
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint Audit.Weyl
variable {b s a l m w ℓ : ℕ} {p : Params} {f g : Masks}

def RowSpec (p : Params) (b w a m : ℕ) (f : Masks) (u : Rows b (height p b) depth) :=
  u.size = b^(a+m+a) ∧ u.err ≤ 1/(height p b:ℝ)^28 ∧
  u.f = fourierAL (b^(a+m+a)) (digitsAJ b (a+m+a) (fun i => f (w+i))) ∧
  u.g = fourierAL (b^(a+m+a))
    (projectedAL (spectrum p b) b a m (fun i => f (w+i)))

theorem make_rows (hf : b ∈ powTwoFamily) (hb : 2 ≤ b) (he : b=2^s)
    (cheap : priceAL s^(4*depth) ≤ (b:ℝ)) (hQ : 2 ≤ height p b)
    (hu : height p b ^ 40 ≤ b^a) (hv : height p b ^ 40 ≤ b^m)
    (hl : (height p b+1)^4 ≤ b^ℓ) (hm : 2*ℓ ≤ m)
    (hc : cap b f) {I : Finset ℕ} {L : ℕ}
    (quiet : ∀ i < L, i ∉ I → ∃ β : ℝ, f i = betaAL β)
    (h : thinAK I depth L w) (hs : L = w+(a+m+a)+w) :
    ∃ u, RowSpec p b w a m f u := by
  have hh : height p b ≤ b^a := (Nat.le_self_pow (by decide : 40 ≠ 0) _).trans hu
  have ht : ∀ i < a+m+a, flagAK I (w+i) = 0 → ∃ β : ℝ, f (w+i) = betaAL β := by
    intro i hi hi'
    apply quiet _ (by omega)
    simpa [flagAK] using hi'
  let u := pack hf hb he (by decide : 0 < depth) cheap (by omega : 0 < height p b)
    hh hl hm (fun i => f (w+i)) (fun i => hc (w+i)) (fun i => flagAK I (w+i))
    ht (flags_cut h hs)
  exact ⟨u,rfl,loss_tiny hQ hu hv,rfl,rfl⟩

set_option maxHeartbeats 1600000 in
theorem apply_rows (hf : b ∈ powTwoFamily) (hb : 400000000 ≤ b)
    (hbase : exp (100000000*b) ≤ (height p b:ℝ)) (hw : 10*w ≤ rootLen b)
    (hl : ∀ n ∈ A b, len b (n^2) = w+(a+m+a)+w ∧ len b (n^3) = w+(a+l+a)+w)
    (hg : guard p b = w+a) (h2 : a+m+a ≤ b) (h3 : a+l+a ≤ b)
    (h₂ : cap b f) (h₃ : cap b g) {u v : Rows b (height p b) depth}
    (hu : RowSpec p b w a m f u) (hv : RowSpec p b w a l g v) :
    ‖∑ n ∈ A b, compareAt p b (w+(a+m+a)+w) (w+(a+l+a)+w) f g n‖ ≤
        exp (-101*b)*(A b).card := by
  have hp : 0 < b := by omega
  have hs := response_saves hf hb hbase hw hl h₂ h₃ u v hu.1 hv.1
  have lu : u.size ≤ b^b := hu.1.trans_le (Nat.pow_le_pow_right hp h2)
  have lv : v.size ≤ b^b := hv.1.trans_le (Nat.pow_le_pow_right hp h3)
  have hh := Rows.summed (by omega) hbase (Nat.cast_nonneg _) hs
    (response_cap hp h₂ h₃) hu.2.1 hv.2.1 lu lv
  rw [hu.1,hv.1] at hh
  simp only [Rows.delta,hu.2.2.1,hv.2.2.1,hu.2.2.2,hv.2.2.2,sub_mul,sum_sub_distrib] at hh
  rw [row_identity hp,row_identity hp,← sum_sub_distrib] at hh
  apply le_trans _ hh
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro n _
  rw [compareAt,hg,show w+(a+m+a)+w-2*(w+a)=m by omega,
    show w+(a+l+a)+w-2*(w+a)=l by omega,cut_raw b w (a+m+a) f,cut_raw b w (a+l+a) g,
    cut_project _ b w a m f,cut_project _ b w a l g]
  unfold fixedEnds
  rw [mul_mul_mul_comm (outer b w (a+m+a) f (n^2)) _ (outer b w (a+l+a) g (n^3)),
    mul_mul_mul_comm (outer b w (a+m+a) f (n^2)) _ (outer b w (a+l+a) g (n^3))]

end Niceness.SparseWork
