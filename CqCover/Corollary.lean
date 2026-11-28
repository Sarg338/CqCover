/-
The Proposition and the Corollary of `Cq_family_general_m.md`, as stated in `Spec.lean`:

  * `hypothesisHolds : HypothesisHolds`     (H_m) holds for every finite field and every m ≥ 3;
  * `familyCorollary : FamilyCorollary`     C_q(3m-1, 2m-1, 2) = q^(2m) + q^m + q^2 + q + 1 for
                                            every finite field and every m ≥ 3, no hypothesis.

(H_m): m ≥ 4 is `hypothesisH_of_four_le` (`HMain.lean`); m = 3 is `hypothesisH_two_three`
(`TheoremA.lean`, q = 2) and `hypothesisH_three_of_three_le` (`H3.lean`, q ≥ 3).
-/
import Mathlib
import CqCover.Main
import CqCover.TheoremA
import CqCover.HMain
import CqCover.H3

namespace CqCover

/-- (H_m) for every `m ≥ 4`, restated: the Corollary for `m ≥ 4` does not depend on `H3.lean`. -/
theorem familyCorollary_of_four_le (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 4 ≤ m) :
    coveringNumber K (3 * m - 1) (2 * m - 1) = bStar (Fintype.card K) m :=
  familyTheorem K m (by omega) (hypothesisH_of_four_le K m hm)

/-- The Proposition: (H_m) holds for every finite field and every `m ≥ 3`. -/
theorem hypothesisHolds : HypothesisHolds := by
  intro K _ _ m hm
  rcases Nat.lt_or_ge m 4 with h | h
  · obtain rfl : m = 3 := by omega
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    rcases Nat.lt_or_ge (Fintype.card K) 3 with hq | hq
    · exact hypothesisH_two_three K (by omega)
    · exact hypothesisH_three_of_three_le K hq
  · exact hypothesisH_of_four_le K m h

/-- The Corollary: no hypothesis. -/
theorem familyCorollary : FamilyCorollary :=
  fun K _ _ m hm => familyTheorem K m hm (hypothesisHolds K m hm)

end CqCover
