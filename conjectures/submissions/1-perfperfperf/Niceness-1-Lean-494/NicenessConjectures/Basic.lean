/-
  Shared definitions for the niceness conjectures (conjectures/README.md).

  Conventions.
  * Digits come from Mathlib's `Nat.digits b x`, least significant first, with
    no leading zeros, so `Nat.digits b 0 = []`.
  * `dig b x i` is the digit of `x` at position `i` (counted from 0 at the units
    digit), padded with zeros above the leading digit.
  * Every finite set of roots is a `Finset` cut out of an explicit range. The
    range is only there to make the set finite and computable; the lemmas in
    `Lemmas.lean` prove that no root is lost by the cut.
-/
import Mathlib

namespace Niceness

/-! ### Digits -/

/-- ℓ(x): the number of base-`b` digits of `x` (zero has none). -/
def len (b x : ℕ) : ℕ := (Nat.digits b x).length

/-- The digit of `x` at position `i`, counted from 0 at the units digit. -/
def dig (b x i : ℕ) : ℕ := x / b ^ i % b

/-- The bottom `k` digits of `x`, zeros included, least significant first. -/
def lowDigits (b x k : ℕ) : List ℕ := (List.range k).map (dig b x)

/-- The output word of `n` for the exponent pair `(e₁, e₂)`: the digits of
`n ^ e₁` followed by those of `n ^ e₂`. Only the multiset of letters matters. -/
def word (b e₁ e₂ n : ℕ) : List ℕ := Nat.digits b (n ^ e₁) ++ Nat.digits b (n ^ e₂)

/-- A word is pandigital in base `b` if it uses each of `0, …, b-1` exactly once. -/
def Pandigital (b : ℕ) (w : List ℕ) : Prop := w.Perm (List.range b)

instance (b : ℕ) (w : List ℕ) : Decidable (Pandigital b w) :=
  inferInstanceAs (Decidable (w.Perm _))

/-- **Nice**: `n²` and `n³` together use every base-`b` digit exactly once.
(This forces `ℓ(n²) + ℓ(n³) = b`.) -/
def Nice (b n : ℕ) : Prop := Pandigital b (word b 2 3 n)

instance (b : ℕ) : DecidablePred (Nice b) := fun _ =>
  inferInstanceAs (Decidable (Pandigital b _))

/-- Number of distinct letters in the output word of `n` (squares and cubes). -/
def distinctLetters (b n : ℕ) : ℕ := (word b 2 3 n).toFinset.card

/-! ### Bases -/

/-- Admissible bases: `b ≢ 1 (mod 5)` (length) and `b ≢ 3 (mod 4)` (digit sum). -/
def Admissible (b : ℕ) : Prop := b % 5 ≠ 1 ∧ b % 4 ≠ 3

/-- ℬ = {2ᵏ : k ≥ 3, 4 ∤ k}, the powers of two that admit roots. -/
def powTwoFamily : Set ℕ := {b | ∃ k, 3 ≤ k ∧ ¬ 4 ∣ k ∧ b = 2 ^ k}

/-! ### Candidate roots -/

/-- L = ⌊(b+3)/5⌋, the number of digits of every root in base `b`. -/
def rootLen (b : ℕ) : ℕ := (b + 3) / 5

/-- An upper bound on the digit count of a root for the pair `(e₁, e₂)`:
`ℓ(n^e) ≥ e(ℓ(n)-1)+1`, so `ℓ(n) - 1 ≤ (b-2)/(e₁+e₂)`. -/
def rootBound (b e₁ e₂ : ℕ) : ℕ := (b - 2) / (e₁ + e₂) + 1

/-- Roots whose two powers have `b` digits in total (I_b for `(2,3)`). -/
def lengthRoots (b e₁ e₂ : ℕ) : Finset ℕ :=
  (Finset.range (b ^ rootBound b e₁ e₂)).filter
    (fun n => len b (n ^ e₁) + len b (n ^ e₂) = b)

/-- The digit-sum condition: a pandigital word has digit sum `b(b-1)/2`, and a
number is congruent to its digit sum mod `b-1`. -/
def DigitSumOK (b e₁ e₂ n : ℕ) : Prop := n ^ e₁ + n ^ e₂ ≡ b * (b - 1) / 2 [MOD b - 1]

instance (b e₁ e₂ : ℕ) : DecidablePred (DigitSumOK b e₁ e₂) := fun _ =>
  inferInstanceAs (Decidable (Nat.ModEq _ _ _))

/-- Roots passing both the length and the digit-sum conditions (A_b for `(2,3)`). -/
def sieveRoots (b e₁ e₂ : ℕ) : Finset ℕ :=
  (lengthRoots b e₁ e₂).filter (DigitSumOK b e₁ e₂)

/-- I_b: roots whose square and cube have `b` digits in total, `ℓ(n²) + ℓ(n³) = b`. -/
abbrev I (b : ℕ) : Finset ℕ := lengthRoots b 2 3

/-- A_b: the roots in I_b that also pass the digit-sum sieve. -/
abbrev A (b : ℕ) : Finset ℕ := sieveRoots b 2 3

/-- The nice numbers of base `b`, in increasing order. -/
def niceList (b : ℕ) : List ℕ := ((I b).filter (Nice b)).sort (· ≤ ·)

/-! ### Pair-balanced roots (even `b = 2m`) -/

/-- Each label pair `{2i, 2i+1}`, `i < m`, supplies exactly two letters of `w`. -/
def PairBalanced (b : ℕ) (w : List ℕ) : Prop :=
  ∀ i < b / 2, w.count (2 * i) + w.count (2 * i + 1) = 2

instance (b : ℕ) (w : List ℕ) : Decidable (PairBalanced b w) :=
  inferInstanceAs (Decidable (∀ i < b / 2, _))

/-- Number of pairs that use their even label twice (and the odd one not at all). -/
def evenDoubled (b : ℕ) (w : List ℕ) : ℕ :=
  ((Finset.range (b / 2)).filter (fun i => w.count (2 * i) = 2)).card

/-- Number of pairs that use their odd label twice. -/
def oddDoubled (b : ℕ) (w : List ℕ) : ℕ :=
  ((Finset.range (b / 2)).filter (fun i => w.count (2 * i + 1) = 2)).card

/-- A pair-balanced word at level `j`: `j` pairs double their even label and `j`
double their odd label, so exactly `2j` labels are missing. For roots passing the
digit-sum sieve the two counts are always equal (README, Notation), so requiring
both loses nothing; `Checks.lean` confirms this on small bases. -/
def AtLevel (b j : ℕ) (w : List ℕ) : Prop :=
  PairBalanced b w ∧ evenDoubled b w = j ∧ oddDoubled b w = j

instance (b j : ℕ) (w : List ℕ) : Decidable (AtLevel b j w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Q_j(b) for the pair `(e₁, e₂)`: pair-balanced roots in the sieve at level `j`.
`Q b 2 3 0` counts nice numbers; `Q b 1 2 j` is the `(n, n²)` version. -/
def Q (b e₁ e₂ j : ℕ) : ℕ :=
  ((sieveRoots b e₁ e₂).filter (fun n => AtLevel b j (word b e₁ e₂ n))).card

end Niceness
