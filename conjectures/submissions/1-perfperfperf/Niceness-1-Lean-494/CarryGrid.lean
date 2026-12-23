import CarryCauchy

/-!
# Partitioning into coarse cells at the proper vertices

The empty vertex and the singletons locate the base and increments
to a prescribed tolerance, outside a small wraparound set. All tests
are made at proper vertices, so the top vertex stays untouched.
-/
noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s b J D : ℕ}

def mesh (b J : ℕ) := b / J + 1
def radius (s b J : ℕ) := (1+2*s) * mesh b J
def Safe (D : ℕ) (x : Fin b) : Prop := D ≤ x.val ∧ x.val + D < b

theorem mesh_pos (b J : ℕ) : 0 < mesh b J := Nat.succ_pos _

variable [NeZero J]

def bin (J : ℕ) [NeZero J] (x : Fin b) : Fin J :=
  ⟨x.val / mesh b J, (Nat.div_lt_iff_lt_mul (mesh_pos b J)).mpr (by
    rw [mesh, Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div b J
    have := Nat.mod_lt b (NeZero.pos J)
    omega)⟩

theorem bin_le {x y : Fin b} (he : bin J x = bin J y) :
    x.val ≤ y.val + mesh b J := by
  have hd : x.val / mesh b J = y.val / mesh b J := congrArg Fin.val he
  have ha := Nat.mod_add_div x.val (mesh b J)
  rw [hd] at ha
  have := Nat.mod_lt x.val (mesh_pos b J)
  have := Nat.mod_add_div y.val (mesh b J)
  omega

def Close (D x y : ℕ) : Prop := x ≤ y+D ∧ y ≤ x+D


variable [NeZero b]

def key (J : ℕ) [NeZero J] (w : Draw s b) : Face s → Fin J :=
  fun A => if A = univ then 0 else bin J (digit w 0 A)

variable {w z : Draw s b}

theorem key_close (h : key J w = key J z) {A : Face s} (ha : A ≠ univ) :
    Close (mesh b J) (digit w 0 A).val (digit z 0 A).val := by
  have he : bin J (digit w 0 A) = bin J (digit z 0 A) := by
    simpa only [key,ite_eq_right ha] using congrFun h A
  exact ⟨bin_le he,bin_le he.symm⟩

theorem key_base (hs : 2 ≤ s) (h : key J w = key J z) :
    Close (mesh b J) w.1.val z.1.val := by
  have ha : (∅ : Face s) ≠ univ := fun h => by
    have := congrArg card h
    simp at this
    omega
  have hx (w : Draw s b) : (digit w 0 ∅).val = w.1.val := by
    change (raw w ∅ + 0) % b = _
    simp [raw,Nat.mod_eq_of_lt w.1.isLt]
  simpa only [hx] using key_close h ha

theorem key_inc (hs : 2 ≤ s) (h : key J w = key J z) (i : Fin s)
    (hsafe : Safe (2 * mesh b J) (w.2 i)) :
    Close (2 * mesh b J) (w.2 i).val (z.2 i).val := by
  have ha : ({i} : Face s) ≠ univ := fun h => by
    have := congrArg card h
    simp at this
    omega
  have hx (w : Draw s b) :
      (digit w 0 {i}).val = w.1.val + (w.2 i).val ∨
      (digit w 0 {i}).val + b = w.1.val + (w.2 i).val := by
    have ht : (digit w 0 {i}).val = (w.1.val + (w.2 i).val)%b := by
      change (raw w {i} + 0) % b = _
      simp [raw]
    rw [ht]
    rcases lt_or_ge (w.1.val + (w.2 i).val) b with hl|hl
    · exact Or.inl (Nat.mod_eq_of_lt hl)
    · right
      rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]
      omega
  have h0 := key_base hs h
  have h1 := key_close h ha
  unfold Close at *
  unfold Safe at hsafe
  rcases hx w with hw | hw <;> rcases hx z with hz | hz <;> omega

theorem raw_close (hs : 2 ≤ s) (h : key J w = key J z)
    (hsafe : ∀ i, Safe (2 * mesh b J) (w.2 i)) (A : Face s) :
    Close (radius s b J) (raw w A) (raw z A) := by
  have hx := key_base hs h
  have hi := fun i => key_inc hs h i (hsafe i)
  have h1 := sum_le_sum (s := A) fun i _ => (hi i).1
  have h2 := sum_le_sum (s := A) fun i _ => (hi i).2
  have ha : A.card ≤ s := by simpa using card_le_univ A
  have h3 := Nat.mul_le_mul_right (2 * mesh b J) ha
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h1 h2
  unfold Close at hx
  unfold Close raw radius
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm 2 s,Nat.mul_assoc]
  omega

end Niceness.Audit.Carry
