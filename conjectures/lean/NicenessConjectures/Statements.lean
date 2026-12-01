/-
  The twelve niceness conjectures, stated in Lean.

  Each conjecture is a `Prop`-valued definition `conjN`, numbered as in
  conjectures/README.md. Nothing here is proved and there is no `sorry`:
  settling conjecture N means proving `conjN` or `¬ conjN`.
-/
import NicenessConjectures.Basic
import NicenessConjectures.Machine

open Filter Asymptotics

namespace Niceness

/-! ### 1. Recover the last two labels -/

/-- For all sufficiently large `b ∈ ℬ`, with `m = b/2`: `Q₀(b) ≥ Q₁(b)/(m(m-1))`,
written without division as `Q₁ ≤ m(m-1)·Q₀`. -/
def conj1 : Prop :=
  ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b → Q b 2 3 1 ≤ (b / 2) * (b / 2 - 1) * Q b 2 3 0

/-! ### 2. Beat meet-in-the-middle -/

/-- There are `ε > 0`, a fixed program and a function `g = o(L)` such that, for
every base `b ≥ 2`, the program, given `b`, outputs the nice numbers of base `b`
in increasing order at cost at most `b^{(1/2-ε)L + g(b)}`. -/
def conj2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ p : RAM.Program, ∃ g : ℕ → ℝ,
    g =o[atTop] (fun b => (rootLen b : ℝ)) ∧
    ∀ b : ℕ, 2 ≤ b →
      RAM.RunsWithin p [b] ((b : ℝ) ^ ((1 / 2 - ε) * rootLen b + g b))
        (fun t => RAM.outputList t = niceList b)

/-! ### 3. The middle of the cube uses the leftover alphabet -/

/-- The middle third of the cube: digits at positions `L, …, 2L-1`. -/
def cubeMiddle (b n : ℕ) : List ℕ :=
  (List.range (rootLen b)).map (fun i => dig b (n ^ 3) (rootLen b + i))

/-- The `b - L` output digits outside the middle third: all digits of `n²` and
the digits of `n³` at positions below `L` or from `2L` up to its top digit. -/
def cubeExterior (b n : ℕ) : List ℕ :=
  Nat.digits b (n ^ 2) ++
    (((List.range (len b (n ^ 3))).filter
        (fun i => decide (i < rootLen b ∨ 2 * rootLen b ≤ i))).map (dig b (n ^ 3)))

/-- The exterior digits are distinct, and every middle digit is a label the
exterior does not use (repeats inside the middle are allowed). -/
def MiddleUsesLeftover (b n : ℕ) : Prop :=
  (cubeExterior b n).Nodup ∧ ∀ d ∈ cubeMiddle b n, d ∉ cubeExterior b n

instance (b : ℕ) : DecidablePred (MiddleUsesLeftover b) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- For every sufficiently large `b ∈ ℬ`, at least `e^{-0.85 b}·|A_b|` roots in
`A_b` have the property above. -/
def conj3 : Prop :=
  ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    Real.exp (-(85 / 100) * b) * (A b).card ≤ ((A b).filter (MiddleUsesLeftover b)).card

/-! ### 4. A subquadratic join through the middle of the cube -/

/-- The common leading digits of `u` and `v`, at most `k` of them, most
significant first; none if `u` and `v` have different lengths. Applied to the
powers of the two ends of an interval of roots, these digits are shared by the
powers of every root in the interval. -/
def commonTop (b u v k : ℕ) : List ℕ :=
  if len b u = len b v then
    ((((Nat.digits b u).reverse.zip (Nat.digits b v).reverse).takeWhile
        (fun q => decide (q.1 = q.2))).map Prod.fst).take k
  else []

/-- The digits of `n = x·B + y` forced by the ends (`s = ⌊L/2⌋`, `B = bˢ`): the
bottom `s` digits of `n²` and `n³` (set by `y`), and the common leading digits,
capped at `s`, of the squares and of the cubes of the interval's ends `xB` and
`xB + B - 1` (set by `x`). -/
def forcedDigits (b x y : ℕ) : List ℕ :=
  let s := rootLen b / 2
  let B := b ^ s
  let n := x * B + y
  lowDigits b (n ^ 2) s ++ lowDigits b (n ^ 3) s ++
    commonTop b ((x * B) ^ 2) ((x * B + B - 1) ^ 2) s ++
    commonTop b ((x * B) ^ 3) ((x * B + B - 1) ^ 3) s

/-- The `s` cube digits starting at position `L`. -/
def joinWindow (b x y : ℕ) : List ℕ :=
  let s := rootLen b / 2
  let n := x * b ^ s + y
  (List.range s).map (fun i => dig b (n ^ 3) (rootLen b + i))

/-- A pair `(x, y)` passes: `n ∈ A_b`, the forced digits are distinct, and none
of them appears in the window. -/
def JoinPasses (b x y : ℕ) : Prop :=
  x * b ^ (rootLen b / 2) + y ∈ A b ∧ (forcedDigits b x y).Nodup ∧
    ∀ d ∈ forcedDigits b x y, d ∉ joinWindow b x y

instance (b x y : ℕ) : Decidable (JoinPasses b x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The passing pairs of `X × Y`. -/
def joinOutput (b : ℕ) (X Y : List ℕ) : List (ℕ × ℕ) :=
  (X ×ˢ Y).filter (fun q => decide (JoinPasses b q.1 q.2))

/-- Valid join inputs: distinct prefixes `x` with `L - s` digits (so `xB + y` has
`L` digits) and distinct suffixes `y < B`. -/
def JoinInput (b : ℕ) (X Y : List ℕ) : Prop :=
  let s := rootLen b / 2
  X.Nodup ∧ Y.Nodup ∧
    (∀ x ∈ X, b ^ (rootLen b - s - 1) ≤ x ∧ x < b ^ (rootLen b - s)) ∧
    (∀ y ∈ Y, y < b ^ s)

/-- There are `δ > 0`, a fixed program and constants `C, k` such that for every
base `b ≥ 2` and valid lists `X, Y` (each of length at most `M`), the program
lists all `Z` passing pairs at cost at most `C·bᵏ·(1 + M^{2-δ} + Z)`. Input
layout: `b, |X|, X…, |Y|, Y…`; output: the passing pairs in any order. -/
def conj4 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ p : RAM.Program, ∃ C k : ℕ,
    ∀ b : ℕ, 2 ≤ b → ∀ X Y : List ℕ, JoinInput b X Y →
      RAM.RunsWithin p ([b, X.length] ++ X ++ [Y.length] ++ Y)
        (C * (b : ℝ) ^ k *
          (1 + (max X.length Y.length : ℝ) ^ (2 - δ) + (joinOutput b X Y).length))
        (fun t => (RAM.outputPairs t).Perm (joinOutput b X Y))

/-! ### 5. k-nice numbers in a fixed base -/

/-- `n` is `k`-nice in base `b`: `n²` and `n³` together use every digit exactly
`k` times. -/
def KNice (b k n : ℕ) : Prop := ∀ d < b, (word b 2 3 n).count d = k

/-- The necessary conditions for `k`-nice roots can be met: some root has
`ℓ(n²) + ℓ(n³) = kb` and the matching digit sum `n² + n³ ≡ k·b(b-1)/2 (mod b-1)`. -/
def KFeasible (b k : ℕ) : Prop :=
  ∃ n, len b (n ^ 2) + len b (n ^ 3) = k * b ∧
    n ^ 2 + n ^ 3 ≡ k * (b * (b - 1) / 2) [MOD b - 1]

/-- There is `b₀` such that in every base `b ≥ b₀`, every sufficiently large
feasible `k` has a `k`-nice number. -/
def conj5 : Prop :=
  ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → KFeasible b k → ∃ n, KNice b k n

/-! ### 6. Atypically diverse roots -/

/-- Some fixed `θ > 1 - 1/e` such that every sufficiently large admissible base
has a root in I_b using at least `θb` distinct digit values. -/
def conj6 : Prop :=
  ∃ θ : ℝ, 1 - Real.exp (-1) < θ ∧ ∃ B : ℕ, ∀ b : ℕ, B ≤ b → Admissible b →
    ∃ n ∈ I b, θ * b ≤ distinctLetters b n

/-- Constructive form: a fixed program, given any `b ∈ ℬ`, outputs in `poly(b)`
cost a root in I_b using at least `3b/4` distinct values. The root is read from
cell 0. (Witnesses for `b = 8` and `b = 32` are checked in `Checks.lean`.) -/
def conj6constructive : Prop :=
  ∃ p : RAM.Program, ∃ C k : ℕ, ∀ b ∈ powTwoFamily,
    RAM.RunsWithin p [b] (C * (b : ℝ) ^ k)
      (fun t => t.mem 0 ∈ I b ∧ 3 * b ≤ 4 * distinctLetters b (t.mem 0))

/-! ### 7. Pandigital splits have no Fourier structure beyond the digit sum -/

/-- 𝒫: pairs `(X, Y)` with `ℓ(X) = s`, `ℓ(Y) = c` whose digits together are
`0, …, b-1` once each. -/
def splits (b s c : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (b ^ s)) ×ˢ (Finset.range (b ^ c))).filter
    (fun q => len b q.1 = s ∧ len b q.2 = c ∧
      Pandigital b (Nat.digits b q.1 ++ Nat.digits b q.2))

/-- F(θ) = |𝒫|⁻¹ Σ_{(X,Y) ∈ 𝒫} e(θ₁X + θ₂Y), with `e(t) = exp(2πit)`. -/
noncomputable def splitFourier (b s c : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ((splits b s c).card : ℂ)⁻¹ * ∑ q ∈ splits b s c,
    Complex.exp (2 * Real.pi * Complex.I * ((θ₁ * q.1 + θ₂ * q.2 : ℝ) : ℂ))

open Classical in
/-- The number of phases `θ₁bᵖ` (`p < s`) and `θ₂b^q` (`q < c`) outside the arc
`[α, α + w]` of ℝ/ℤ. -/
noncomputable def phasesOutside (b s c : ℕ) (θ₁ θ₂ α w : ℝ) : ℕ :=
  ((Finset.range s).filter (fun p => ¬ Int.fract (θ₁ * (b : ℝ) ^ p - α) ≤ w)).card +
  ((Finset.range c).filter (fun q => ¬ Int.fract (θ₂ * (b : ℝ) ^ q - α) ≤ w)).card

/-- Absolute constants `c₀, C > 0`: whenever `|F(θ)| ≥ e^{-δb}`, all but `Cδb`
of the `b` phases lie in one arc of length `c₀/b`. -/
def conj7 : Prop :=
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
    ∀ b s c : ℕ, 2 ≤ b → s + c = b → 1 ≤ s → 1 ≤ c →
      ∀ δ θ₁ θ₂ : ℝ, Real.exp (-δ * b) ≤ ‖splitFourier b s c θ₁ θ₂‖ →
        ∃ α : ℝ, (phasesOutside b s c θ₁ θ₂ α (c₀ / b) : ℝ) ≤ C * δ * b

/-! ### 8. The last two labels for (n, n²) -/

/-- m(m-1)·Q₀ / (4·Q₁) for the pair `(n, n²)`, with `m = b/2`. -/
def ratio8 (b : ℕ) : ℚ :=
  ((b / 2 : ℕ) : ℚ) * ((b / 2 - 1 : ℕ) : ℚ) * Q b 1 2 0 / (4 * Q b 1 2 1)

/-- For `b ∈ {24, 26, 30}`: `Q₁ > 0` and `1/2 ≤ m(m-1)Q₀/(4Q₁) ≤ 2`. -/
def conj8 : Prop :=
  ∀ b ∈ ({24, 26, 30} : Finset ℕ), 0 < Q b 1 2 1 ∧ 1 / 2 ≤ ratio8 b ∧ ratio8 b ≤ 2

/-! ### 9. Pandigital cube counts -/

/-- `ℓ(n³) ≤ b` forces `n < b^{⌊(b-1)/3⌋+1}`. -/
def cubeRange (b : ℕ) : Finset ℕ := Finset.range (b ^ ((b - 1) / 3 + 1))

/-- P₃(b): the `n` whose cube has exactly `b` digits, each of `0, …, b-1` once. -/
def P3 (b : ℕ) : ℕ := ((cubeRange b).filter (fun n => Pandigital b (Nat.digits b (n ^ 3)))).card

/-- N(b): the `n` with `ℓ(n³) = b` and `n³ ≡ b(b-1)/2 (mod b-1)`. -/
def N3 (b : ℕ) : ℕ :=
  ((cubeRange b).filter (fun n => len b (n ^ 3) = b ∧ n ^ 3 ≡ b * (b - 1) / 2 [MOD b - 1])).card

/-- β(b): the share of residues `t mod b³` whose cube has three distinct bottom
digits, divided by `(1 - 1/b)(1 - 2/b)`. -/
def beta3 (b : ℕ) : ℚ :=
  (((Finset.range (b ^ 3)).filter
      (fun t => [dig b (t ^ 3) 0, dig b (t ^ 3) 1, dig b (t ^ 3) 2].Nodup)).card / (b : ℚ) ^ 3) /
    ((1 - 1 / (b : ℚ)) * (1 - 2 / (b : ℚ)))

/-- E₃(b) = N(b)·(b-1)·b!/bᵇ·β(b). -/
def E3 (b : ℕ) : ℚ := N3 b * ((b : ℚ) - 1) * b.factorial / (b : ℚ) ^ b * beta3 b

/-- P₃(27) + P₃(28) + P₃(30) is within `[0.9, 1.1]` times E₃(27) + E₃(28) + E₃(30)
(about 2,338.2). -/
def conj9 : Prop :=
  (9 / 10 : ℚ) * (E3 27 + E3 28 + E3 30) ≤ ((P3 27 + P3 28 + P3 30 : ℕ) : ℚ) ∧
    ((P3 27 + P3 28 + P3 30 : ℕ) : ℚ) ≤ (11 / 10 : ℚ) * (E3 27 + E3 28 + E3 30)

/-! ### 10. Exact balance between the two alphabet halves -/

/-- Output digits (with multiplicity) below `b/2`. -/
def lowHalfCount (b n : ℕ) : ℕ := (word b 2 3 n).countP (fun d => decide (d < b / 2))

/-- An absolute `c > 0` such that, for all sufficiently large `b ∈ ℬ`, at least
`c·|A_b|/√b` roots in A_b have exactly `b/2` output digits below `b/2`. -/
def conj10 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b ∈ powTwoFamily, B ≤ b →
    c * (A b).card / Real.sqrt b ≤ ((A b).filter (fun n => lowHalfCount b n = b / 2)).card

/-! ### 11. Collision-free endings of the two powers -/

/-- The roots `r < pᵏ` with `r ≡ 2 (mod p)`. -/
def endingRoots (p k : ℕ) : Finset ℕ := (Finset.range (p ^ k)).filter (fun r => r % p = 2)

/-- P_p: the probability, for `r` uniform among those roots with `k = ⌊p/5⌋`,
that the bottom `k` digits of `r²` and of `r³` (zeros included) are `2k`
distinct values. -/
def endingProb (p : ℕ) : ℚ :=
  let k := p / 5
  (((endingRoots p k).filter (fun r => (lowDigits p (r ^ 2) k ++ lowDigits p (r ^ 3) k).Nodup)).card
    : ℚ) / (endingRoots p k).card

/-- The random-digit value (p-2)_{2k-2}/p^{2k-2}. -/
def endingModel (p : ℕ) : ℚ :=
  let k := p / 5
  ((p - 2).descFactorial (2 * k - 2) : ℚ) / (p : ℚ) ^ (2 * k - 2)

/-- P_p = model·exp(o(p)) over primes `p ≡ 13 (mod 20)`: for every `ε > 0`, the
ratio is eventually within `[e^{-εp}, e^{εp}]`. -/
def conj11 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → p % 20 = 13 → P₀ ≤ p →
    Real.exp (-ε * p) ≤ ((endingProb p / endingModel p : ℚ) : ℝ) ∧
      ((endingProb p / endingModel p : ℚ) : ℝ) ≤ Real.exp (ε * p)

/-! ### 12. Roots made of two constant runs -/

/-- If `n` is written in base `b` as `u ≥ 1` copies of `a` followed by `v ≥ 1`
copies of `c`, with `a ≠ c` and `a ≠ 0`, and `n` is nice, then `b = 10` and
`n = 69`. (`Nat.digits` is least significant first, so the `c`-run comes first.) -/
def conj12 : Prop :=
  ∀ b n u v a c : ℕ, 2 ≤ b → 1 ≤ u → 1 ≤ v → a ≠ c → a ≠ 0 → a < b → c < b →
    Nat.digits b n = List.replicate v c ++ List.replicate u a →
    Nice b n → b = 10 ∧ n = 69

end Niceness
