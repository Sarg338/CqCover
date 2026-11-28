/-
What the final theorems depend on.  check.sh reads the output of this file: for a complete proof
each line must list exactly `propext`, `Classical.choice`, `Quot.sound`.

`familyTheorem`, `hypothesisHolds` and `familyCorollary` are proofs of the three propositions of
`Spec.lean` (`FamilyTheorem`, `HypothesisHolds`, `FamilyCorollary`).
-/
import CqCover.Main
import CqCover.C2
import CqCover.HMain
import CqCover.H3
import CqCover.Corollary

#print axioms CqCover.familyTheorem
#print axioms CqCover.hypothesisHolds
#print axioms CqCover.familyCorollary
#print axioms CqCover.coveringNumber_8_5_eq_79
#print axioms CqCover.C2_8_5_2
#print axioms CqCover.hypothesisH_of_four_le
#print axioms CqCover.hypothesisH_two_three
#print axioms CqCover.hypothesisH_three_of_three_le
#print axioms CqCover.familyCorollary_of_four_le

-- the statements, as Lean reads them
#check (CqCover.familyTheorem : CqCover.FamilyTheorem)
#check (CqCover.hypothesisHolds : CqCover.HypothesisHolds)
#check (CqCover.familyCorollary : CqCover.FamilyCorollary)
