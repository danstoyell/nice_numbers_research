import AuxLinearWords

/-!
An exact partition in place of smoothing the first cube word.
The partition refines the original word by D. Equality of two bins
after a shift by a multiple of K is independent of the lift by P.
-/
noncomputable section
namespace Niceness.Audit.Bucket
open Finset Real AuxNiceness.C3.Cost.Mid

def index (P K D x : ℕ) := D*x^3/P % (K*D)

variable {P K D x y v q : ℕ}

theorem lt (hK : 0 < K) (hD : 0 < D) (P x : ℕ) : index P K D x < K*D :=
  Nat.mod_lt _ (Nat.mul_pos hK hD)

theorem recover (_hp : 0 < P) (hd : 0 < D) (K x : ℕ) :
    index P K D x / D = x^3/P % K := by
  rw [index,Nat.mod_mul_left_div_self, Nat.div_div_eq_div_mul, mul_comm P,
    Nat.mul_div_mul_left _ _ hd]

def extra (x P q : ℕ) := q*(3*x^2+3*x*P*q+(P*q)^2)

theorem decompose (hp : 0 < P) (D x q : ℕ) :
    D*(x+P*q)^3/P = D*x^3/P+D*extra x P q := by
  rw [show D*(x+P*q)^3 = D*x^3+P*(D*extra x P q) by unfold extra;ring,
    Nat.add_mul_div_left _ _ hp]

theorem same_extra (hv : K ∣ v) (P x q : ℕ) :
    Nat.ModEq K (extra (x+v) P q) (extra x P q) := by
  have e : Nat.ModEq K (x+v) x := by
    rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,Nat.add_zero,Nat.mod_mod]
  have r (u : ℕ) := Nat.ModEq.refl (n := K) u
  exact (r q).mul ((((r 3).mul (e.pow 2)).add ((((r 3).mul e).mul (r P)).mul (r q))).add
    (r ((P*q)^2)))

theorem independent (hp : 0 < P) (hv : K ∣ v) (x q D : ℕ) :
    index P K D (x+P*q) = index P K D (x+P*q+v) ↔
    index P K D x = index P K D (x+v) := by
  rw [show x+P*q+v = x+v+P*q by omega]
  simp only [index,decompose hp]
  have e := ((same_extra hv P x q).mul_left' D).symm
  rw [mul_comm D K] at e
  exact ⟨fun h => Nat.ModEq.add_right_cancel e h, fun h => Nat.ModEq.add h e⟩

end Niceness.Audit.Bucket
