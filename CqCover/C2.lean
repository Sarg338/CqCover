/-
C_2(8,5,2) = 79, with no hypothesis.

`familyTheorem` at m = 3 over a field with two elements, with its hypothesis (H_3) supplied by
Theorem A (`hypothesisH_two_three`: C_2(7,4,2) ≥ 85).  The statements use only the definitions of
`Spec.lean`:  `coveringNumber K 8 5` is the least size of a finite set of 5-dimensional subspaces
of K^8 such that every 2-dimensional subspace lies in a member.
-/
import Mathlib
import CqCover.Main
import CqCover.TheoremA

namespace CqCover

/-- `C_2(8,5,2) = 79` for every field with two elements. -/
theorem coveringNumber_8_5_eq_79 (K : Type) [Field K] [Fintype K] (hq : Fintype.card K = 2) :
    coveringNumber K 8 5 = 79 := by
  have h := familyTheorem K 3 (le_refl 3) (hypothesisH_two_three K hq)
  rw [hq] at h
  norm_num [bStar] at h
  exact h

/-- `C_2(8,5,2) = 79`, stated for the field `ZMod 2`. -/
theorem C2_8_5_2 : coveringNumber (ZMod 2) 8 5 = 79 :=
  coveringNumber_8_5_eq_79 (ZMod 2) (ZMod.card 2)

end CqCover
