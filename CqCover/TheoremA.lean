/-
Part A of `C2_8_5_2_equals_79.md`:  C_2(7,4,2) ≥ 85, which is the hypothesis (H_3) for q = 2.

Stated for any field `K` with two elements.  `HypothesisH K 3` unfolds to
`2^6 + 2^3 + 2^3 + 2^2 + 1 = 85 ≤ coveringNumber K 7 4`.

The proof is in `TheoremAAux1` (abstract counting), `TheoremAAux2` (geometry and the double
counts), `TheoremAAux3` (Lemmas A1, A2, A3 and the local bound (2)) and `TheoremAAux4` (the global
identity (1), the final arithmetic, and the existence of a cover).
-/
import Mathlib
import CqCover.Spec
import CqCover.TheoremAAux4

open Module

namespace CqCover

/-- Theorem A: `C_2(7,4,2) ≥ 85`, i.e. (H_3) for `q = 2`. -/
theorem hypothesisH_two_three (K : Type) [Field K] [Fintype K] (hq : Fintype.card K = 2) :
    HypothesisH K 3 := by
  have hV : finrank K (Fin 7 → K) = 7 := Module.finrank_fin_fun K
  unfold HypothesisH coveringNumber
  rw [hq]
  show 85 ≤ sInf (coverSizes K 7 4)
  refine le_csInf (ta_coverSizes_nonempty K) ?_
  rintro b ⟨D, hD, rfl⟩
  exact ta_bound hq hV D (fun B hB => hD.dim B (Finset.mem_coe.mpr hB))
    (fun L hL => by
      obtain ⟨B, hB, hLB⟩ := hD.cover L hL
      exact ⟨B, Finset.mem_coe.mp hB, hLB⟩)

end CqCover

#print axioms CqCover.hypothesisH_two_three
