import NicenessConjectures.Statements
import Joined

/-! # End-to-end check against the published statement

All names in the expanded version refer to the author's definitions.
There are no additional hypotheses or ambient variables.
-/

theorem last_two_labels : Niceness.conj1 := Niceness.conjecture_one

theorem last_two_labels_expanded :
    ∃ B : ℕ, ∀ b ∈ Niceness.powTwoFamily, B ≤ b →
      Niceness.Q b 2 3 1 ≤ (b / 2) * (b / 2 - 1) * Niceness.Q b 2 3 0 :=
  last_two_labels

#print Niceness.conj1
#print last_two_labels
#print axioms last_two_labels
#print axioms last_two_labels_expanded
