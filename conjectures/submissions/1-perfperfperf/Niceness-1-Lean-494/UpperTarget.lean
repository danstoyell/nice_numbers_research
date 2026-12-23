import UpperWindow

/-! # Identifying the four target factors and controlling the Taylor error -/
noncomputable section
namespace Niceness.Audit.Upper
open Finset Real AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

variable {Q K : ℕ} [NeZero Q]

def slope (x : ℤ) := 3*x^2
def phase (K Q : ℕ) (x : ℤ) : ℝ := K * ((x:ℝ)^3/Q)
def line (K Q : ℕ) (x h z : ℤ) : ℝ := K * (((x+h:ℝ)^3+3*(x:ℝ)^2*z)/Q)
def index (K : ℕ) (x : ℝ) := (⌊x⌋ : ZMod K)

theorem target_word (x h z : ℤ) (f : ZMod K → ℂ) :
    wordAG f (phase K Q (x+h)) (slopeAF Q (slope x) z) =
      f (index K (line K Q x h z)) := by
  let y := slopeAF Q (slope x) z
  have hq := NeZero.pos Q
  have e : (Q:ℤ) ∣ (y.val:ℤ)-z*slope x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [y,slopeAF]
  obtain ⟨p,hp⟩ := e
  have hy : (y.val:ℝ)-z*(3*(x:ℝ)^2) = Q*(p:ℝ) := by unfold slope at hp;exact_mod_cast hp
  have he : (y.val:ℝ)*K/Q + phase K Q (x+h) = line K Q x h z + ((p*K:ℤ):ℝ) := by
    unfold line phase
    push_cast
    field_simp
    linear_combination (K:ℝ)*hy
  unfold wordAG index
  rw [he,Int.floor_add_intCast]
  simp

def pair (Q : ℕ) (f : ZMod K → ℂ) (x h z : ℤ) :=
  f (index K (line K Q x 0 z)) * conj (f (index K (line K Q x h z)))

theorem target_four (x y h z : ℤ) (f : ZMod K → ℂ) :
    targetAH Q (slope x) (slope y) f
      (phase K Q x) (phase K Q (x+h)) (phase K Q y) (phase K Q (y+h)) z =
    pair Q f x h z * conj (pair Q f y h z) := by
  have h0 (a : ℤ) := target_word (Q := Q) a 0 z f
  simp only [add_zero] at h0
  simp only [targetAH,orbitAE,twinsAG,pair,add_zero,target_word,h0,map_mul,
    starRingEnd_self_apply]
  ring

theorem index_stable {x y τ : ℝ} (h : |y-x| ≤ τ) (hx : ¬edgeAD τ x) :
    index K y = index K x := by
  have he := stableAD (W := K) (p := 0) (by simpa using h : |y-x-K*((0:ℤ):ℝ)| ≤ τ) hx
  have hm (a : ℤ) : ((a % (K:ℤ) : ℤ) : ZMod K) = (a:ZMod K) := by
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-(a/K),by rw [Int.emod_def];ring⟩
  simpa only [floorAD,hm,index] using congrArg (fun z : ℤ => (z:ZMod K)) he

omit [NeZero Q] in
theorem taylor {N V R x h z : ℝ} (hr : 0 ≤ R) (hv : R ≤ V) (hn : V ≤ N)
    (hx : |x| ≤ N) (hh : |h| ≤ V) (hz : |z| ≤ R) :
    |(x+h+z)^3 - ((x+h)^3+3*x^2*z)| ≤ 16*N*V*R := by
  have vp : 0 ≤ V := hr.trans hv
  have np := vp.trans hn
  have h1 : |(6*x+3*h)*h*z| ≤ (6*N+3*N)*V*R := by
    rw [abs_mul,abs_mul]
    have h11 : |6*x+3*h| ≤ 6*N+3*N := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),
        abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith
    gcongr
  have h2 : |(3*(x+h)+z)*z*z| ≤ (3*(N+N)+N)*V*R := by
    have h21 : |3*(x+h)+z| ≤ 3*(N+N)+N := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith [abs_add_le x h]
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul h21 (hz.trans hv) (by positivity) (by positivity))
      hz (by positivity) (by positivity)
  rw [show (x+h+z)^3 - ((x+h)^3+3*x^2*z) =
    (6*x+3*h)*h*z+(3*(x+h)+z)*z*z by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Niceness.Audit.Upper
