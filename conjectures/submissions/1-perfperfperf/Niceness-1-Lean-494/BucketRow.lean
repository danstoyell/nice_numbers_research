import BucketGroup

/-! The first square on an aligned cell, before Cauchy over lifts. -/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3 AuxNiceness.C3.Cost AuxNiceness.C3.Cost.Mid
open scoped Classical ComplexConjugate

def product (P K : ℕ) (F U G : ℕ → ℂ) (n : ℕ) :=
  F (n^3/P%K) * (U (n%P) * G n)

def pair (G : ℕ → ℂ) (v x : ℕ) := G x * conj (G (x+v))

def hit (P K D x v : ℕ) : Prop :=
  index P K D x = index P K D (x+v)

def gate (P K D H a v i : ℕ) : Prop :=
  i+v < H ∧ hit P K D (a+i) v

variable {P K D H S m : ℕ}

theorem lifted (hp : 0 < P) (hv : K ∣ m) (a q i d : ℕ) :
    collision H (fun j => index P K D (a+j+P*q)) i (m*d) ↔ gate P K D H a (m*d) i := by
  simp only [collision,gate,hit]
  rw [show a+(i+m*d)+P*q = a+i+P*q+m*d by omega,independent hp (dvd_mul_of_dvd_left hv d)]

theorem row (hp : 0 < P) (hk : 0 < K) (hd : 0 < D)
    (hm : m*S ≤ H) (hv : K ∣ m)
    (F U G : ℕ → ℂ) (hf : ∀ j, ‖F j‖ ≤ 1) (a q : ℕ) :
    (S:ℝ)^2 * ‖∑ i ∈ range H, product P K F U G (a+i+P*q)‖^2 ≤
      ↑(K*D:ℕ) * (4*(H:ℝ)*∑ d ∈ range S, ((S-d:ℕ):ℝ)*∑ i ∈ range H,
        if gate P K D H a (m*d) i then
          (pair (fun x => U (x%P)) (m*d) (a+i) * pair G (m*d) (a+i+P*q)).re else 0) := by
  let f := fun i => U ((a+i)%P)*G (a+i+P*q)
  let u := fun i => index P K D (a+i+P*q)
  let g := fun j => F (j/D)
  have eq (i) : product P K F U G (a+i+P*q) = g (u i) * f i := by
    simp only [product,g,u,f,recover hp hd,Nat.add_mul_mod_self_left]
  simp_rw [eq]
  refine (bound (u := u) (fun i => lt hk hd P _) g (fun j => hf _) f hm).trans_eq ?_
  unfold u
  simp_rw [lifted hp hv]
  congr 2
  apply sum_congr rfl
  intro d _
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · unfold f pair
    rw [show a+(i+m*d)+P*q=a+i+P*q+m*d by omega,← add_assoc a,map_mul]
    congr 1
    ring
  · rfl

end Niceness.Audit.Bucket
