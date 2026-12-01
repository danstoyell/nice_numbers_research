/-
  A cost model for the algorithmic conjectures (2, 4 and the constructive form
  of 6).

  Why a custom model. The conjectures bound running time by `b^{(1/2-ε)L+o(L)}`
  bit operations. Mathlib's Turing-machine time bounds are the wrong yardstick:
  simulating random access on a tape can square the running time, which would
  change the exponent. Circuits are wrong too: for a fixed base the answer is a
  fixed finite list, so a circuit could simply output it. So this file defines a
  single fixed program (uniform in the input) running on a random-access machine
  with **logarithmic cost**: every instruction costs one plus the bit lengths of
  the values and addresses it touches.

  Accounting choices, all standard and all invisible at the precision of the
  conjectures (they change costs by factors polynomial in the bit length, which
  is `poly(b)` here):
  * multiplication, division and remainder are charged linearly in the bit
    lengths, as if done by fast (quasi-linear) arithmetic;
  * memory is unbounded, starts at zero, and is addressed by natural numbers;
  * addresses and constants written in the program are free to name; addresses
    computed at run time (`load`, `store`) are charged by their bit length.

  Input and output. The input list is written into cells `0, 1, 2, …`. On
  halting, cell 0 holds the length `k` of the output and cells `1, …, k` hold the
  output list (`outputList`); pairs are read from cells `1, …, 2k`
  (`outputPairs`).
-/
import Mathlib

namespace Niceness.RAM

/-- Instructions. Cells are named `m[i]`; `d, x, y, a, s` are cell numbers fixed
in the program, `v` a constant, `t` an instruction index. -/
inductive Instr
  /-- `m[d] := v` -/
  | const (d v : ℕ)
  /-- `m[d] := m[x] + m[y]` -/
  | add (d x y : ℕ)
  /-- `m[d] := m[x] - m[y]` (truncated at zero) -/
  | sub (d x y : ℕ)
  /-- `m[d] := m[x] * m[y]` -/
  | mul (d x y : ℕ)
  /-- `m[d] := m[x] / m[y]` (division by zero gives zero) -/
  | div (d x y : ℕ)
  /-- `m[d] := m[x] % m[y]` -/
  | mod (d x y : ℕ)
  /-- `m[d] := m[m[a]]` (indirect read) -/
  | load (d a : ℕ)
  /-- `m[m[a]] := m[s]` (indirect write) -/
  | store (a s : ℕ)
  /-- if `m[x] = 0` jump to instruction `t`, else continue -/
  | jz (x t : ℕ)
  /-- jump to instruction `t` -/
  | jmp (t : ℕ)
  /-- stop -/
  | halt

/-- A program is a finite list of instructions; running off the end halts. -/
abbrev Program := List Instr

/-- Machine state: program counter and memory. -/
structure State where
  pc : ℕ
  mem : ℕ → ℕ

/-- Bit length, the cost of touching a value. -/
def bits (v : ℕ) : ℕ := Nat.size v

/-- An arithmetic instruction `m[d] := f m[x] m[y]` and its cost. -/
def arith (s : State) (d x y : ℕ) (f : ℕ → ℕ → ℕ) : State × ℕ :=
  let r := f (s.mem x) (s.mem y)
  (⟨s.pc + 1, Function.update s.mem d r⟩, 1 + bits (s.mem x) + bits (s.mem y) + bits r)

/-- One step: the next state and the cost of the step, or `none` once halted. -/
def step (p : Program) (s : State) : Option (State × ℕ) :=
  match p[s.pc]? with
  | none => none
  | some .halt => none
  | some (.const d v) => some (⟨s.pc + 1, Function.update s.mem d v⟩, 1 + bits v)
  | some (.add d x y) => some (arith s d x y (· + ·))
  | some (.sub d x y) => some (arith s d x y (· - ·))
  | some (.mul d x y) => some (arith s d x y (· * ·))
  | some (.div d x y) => some (arith s d x y (· / ·))
  | some (.mod d x y) => some (arith s d x y (· % ·))
  | some (.load d a) =>
      let addr := s.mem a
      let v := s.mem addr
      some (⟨s.pc + 1, Function.update s.mem d v⟩, 1 + bits addr + bits v)
  | some (.store a src) =>
      let addr := s.mem a
      let v := s.mem src
      some (⟨s.pc + 1, Function.update s.mem addr v⟩, 1 + bits addr + bits v)
  | some (.jz x t) =>
      some (⟨if s.mem x = 0 then t else s.pc + 1, s.mem⟩, 1 + bits (s.mem x))
  | some (.jmp t) => some (⟨t, s.mem⟩, 1)

/-- `RunsTo p s t c`: started in `s`, program `p` halts in state `t` after
spending total cost `c`. Every step costs at least 1, so `c` also bounds the
number of steps. -/
inductive RunsTo (p : Program) : State → State → ℕ → Prop
  | done (s : State) : step p s = none → RunsTo p s s 0
  | next (s s' t : State) (c c' : ℕ) :
      step p s = some (s', c) → RunsTo p s' t c' → RunsTo p s t (c + c')

/-- The initial state for an input list. -/
def initState (input : List ℕ) : State := ⟨0, fun i => input.getD i 0⟩

/-- The output list: its length in cell 0, its entries in cells `1, 2, …`. -/
def outputList (t : State) : List ℕ := (List.range (t.mem 0)).map (fun i => t.mem (i + 1))

/-- An output list of pairs: the count in cell 0, then the pairs in cells
`1, 2, …` as `x₁, y₁, x₂, y₂, …`. -/
def outputPairs (t : State) : List (ℕ × ℕ) :=
  (List.range (t.mem 0)).map (fun i => (t.mem (2 * i + 1), t.mem (2 * i + 2)))

/-- `p` halts on `input` within cost `T`, in a final state satisfying `post`. -/
def RunsWithin (p : Program) (input : List ℕ) (T : ℝ) (post : State → Prop) : Prop :=
  ∃ t c, RunsTo p (initState input) t c ∧ post t ∧ (c : ℝ) ≤ T

end Niceness.RAM
