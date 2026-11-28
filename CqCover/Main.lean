/-
The target results, stated through the propositions of `Spec.lean`.

check.sh is the test that decides whether the proof is complete (see LEAN_STATUS.md).

  * `lower_bound`    Part 1 of the note: under (H_m) no cover has fewer than b* members.
  * `upper_bound`    the one-section construction: a cover with b* members exists.
  * `familyTheorem`  the Theorem of the note; follows from the two.
-/
import Mathlib
import CqCover.Spec
import CqCover.Conclusion
import CqCover.Construction

open Module

namespace CqCover

/-- Part 1 of the note.  Under (H_m), every finite cover of the lines of `K^(3m-1)` by
`(2m-1)`-dimensional subspaces has at least `b*` members. -/
theorem lower_bound (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m) (hH : HypothesisH K m)
    (D : Finset (Submodule K (Fin (3 * m - 1) → K)))
    (hD : IsLineCover K (2 * m - 1) (D : Set (Submodule K (Fin (3 * m - 1) → K)))) :
    bStar (Fintype.card K) m ≤ D.card :=
  lower_bound_of_config K m hm hH D hD

/-- The one-section construction: a cover with exactly `b*` members exists. -/
theorem upper_bound (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m) :
    bStar (Fintype.card K) m ∈ coverSizes K (3 * m - 1) (2 * m - 1) :=
  construction K m hm

/-- The Theorem of `Cq_family_general_m.md`. -/
theorem familyTheorem : FamilyTheorem := by
  intro K _ _ m hm hH
  apply le_antisymm
  · exact Nat.sInf_le (upper_bound K m hm)
  · apply le_csInf ⟨_, upper_bound K m hm⟩
    rintro b ⟨D, hD, rfl⟩
    exact lower_bound K m hm hH D hD

end CqCover
