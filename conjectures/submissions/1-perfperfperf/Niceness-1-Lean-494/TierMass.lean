import InnerMass
noncomputable section
namespace Niceness.SparseWork
open Finset Real Audit.Joint
open scoped Classical
variable {b s Q k Z a m ℓ : ℕ} {p : Params}

structure Rows (b Q k : ℕ) where
  size : ℕ
  f : ℕ → ℂ
  g : ℕ → ℂ
  err : ℝ
  err_nn : 0 ≤ err
  near : ∀ i ∈ smallAL size Q, ‖f i - g i‖ ≤ err
  short : ((smallAL size Q).card:ℝ) ≤ (b:ℝ)^6 * Q^3
  raw : ∀ Z : ℕ, 0 < Z → (∑ i ∈ smallAL size Z, ‖f i‖) ≤ billAL b k Z
  projected : ∀ Z : ℕ, 0 < Z → (∑ i ∈ smallAL size Z, ‖g i‖) ≤ 2*billAL b k Z

def pack (hf : b ∈ powTwoFamily) (hb : 1 < b) (he : b=2^s) (kp : 0<k)
    (cheap : priceAL s^(4*k)≤(b:ℝ)) (hQ : 0 < height p b)
    (hh : height p b ≤ b^a) (hl : (height p b+1)^4 ≤ b^ℓ) (hm : 2*ℓ ≤ m)
    (f : Masks) (hc : cap b f) (F : ℕ → ℕ)
    (quiet : ∀ i < a+m+a, F i=0 → ∃ β, f i=betaAL β)
    (h : sparseAL (a+m+a) k F) : Rows b (height p b) k where
  size := b^(a+m+a)
  f := fourierAL (b^(a+m+a)) (digitsAJ b (a+m+a) f)
  g := fourierAL (b^(a+m+a)) (projectedAL (spectrum p b) b a m f)
  err := loss (height p b) (b^a) (b^m)
  err_nn := by unfold loss; positivity
  near := fun _ hi => restore_coeff hf hb hh hi hc
  short := card_low hb hQ _
  raw := fun _ hz => boundAL hb he kp hz cheap f hc F quiet h
  projected := fun _ hz => projected_boundAL hb he kp hz cheap f hc F quiet h
    (sample_l1 hf hb hl hm (fun i => hc (a+i)))

namespace Rows
variable (u v : Rows b Q k)
def box (Z : ℕ) := smallAL u.size Z ×ˢ smallAL v.size Z
def delta (r : ℕ × ℕ) := u.f r.1 * v.f r.2 - u.g r.1 * v.g r.2

theorem box_mono {X Y : ℕ} (h : X ≤ Y) : u.box v X ⊆ u.box v Y := by
  have sub (A) : smallAL A X ⊆ smallAL A Y := by
    intro i hi
    obtain ⟨hr,hx⟩ := mem_filter.mp hi
    have hxy : (X:ℝ) ≤ Y := by exact_mod_cast h
    exact mem_filter.mpr ⟨hr,fun hy => hx (fun q hn hq z =>
      lt_of_le_of_lt hxy (hy q hn (hq.trans hxy) z))⟩
  exact product_subset_product (sub _) (sub _)

theorem high_mass (hz : 0 < Z) :
    ∑ r ∈ u.box v Z, ‖u.delta v r‖ ≤ 5*(billAL b k Z)^2 := by
  have hn : 0 ≤ billAL b k Z := by unfold billAL; positivity
  apply (sum_le_sum (fun r _ => norm_sub_le (u.f r.1 * v.f r.2) (u.g r.1 * v.g r.2))).trans
  rw [sum_add_distrib,box,sum_product,sum_product]
  simp only [norm_mul, ← mul_sum, ← sum_mul]
  have a := mul_le_mul (u.raw Z hz) (v.raw Z hz) (by positivity) hn
  have c := mul_le_mul (u.projected Z hz) (v.projected Z hz) (by positivity) (by positivity)
  linarith

theorem diff_mass :
    ∑ i ∈ smallAL u.size Q, ‖u.f i-u.g i‖ ≤ ((b:ℝ)^6 * Q^3)*u.err := by
  apply (sum_le_sum u.near).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right u.short u.err_nn

theorem low_mass (hq : 0 < Q) :
    ∑ r ∈ u.box v Q, ‖u.delta v r‖ ≤
      ((b:ℝ)^6 * Q^3)*billAL b k Q*(u.err+2*v.err) := by
  have ha := u.err_nn
  have hc := v.err_nn
  have hn : 0 ≤ billAL b k Q := by unfold billAL; positivity
  have h (r : ℕ × ℕ) : ‖u.delta v r‖ ≤
      ‖u.f r.1-u.g r.1‖ * ‖v.f r.2‖ + ‖u.g r.1‖ * ‖v.f r.2-v.g r.2‖ := by
    rw [← norm_mul,← norm_mul]
    apply le_trans _ (norm_add_le _ _)
    apply le_of_eq
    unfold delta
    congr 1; ring
  apply (sum_le_sum (fun r _ => h r)).trans
  rw [sum_add_distrib,box,sum_product,sum_product]
  simp only [← mul_sum, ← sum_mul]
  have h1 := mul_le_mul u.diff_mass (v.raw Q hq) (by positivity) (by positivity)
  have h2 := mul_le_mul (u.projected Q hq) v.diff_mass (by positivity) (by positivity)
  linarith

end Rows
end Niceness.SparseWork
