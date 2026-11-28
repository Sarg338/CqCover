/-
Lemma 7 of `Cq_family_general_m.md` (§7): m_B ≥ 1 for every block B, i.e. every block lies in a
hyperplane that contains more than q blocks.

The proof is in `Lemma7Aux.lean` (`l7_final`: a block with m_B = 0 is impossible); here it is
combined with m_B ≥ 0 (Lemma 2).
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Excess
import CqCover.Lemma2
import CqCover.Lemma3
import CqCover.Lemma3b
import CqCover.Lemma5
import CqCover.Lemma6
import CqCover.Lemma7Aux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- Lemma 7. -/
theorem mOf_block_pos (c : Config K V ι m) (hH : HypothesisH K m) (i : ι) :
    1 ≤ mOf c (c.B i) := by
  classical
  have h0 : 0 ≤ mOf c (c.B i) := by
    unfold mOf
    exact Finset.sum_nonneg fun H hH' =>
      uOf_nonneg c hH H (mem_hyperplanes.mp (Finset.mem_filter.mp hH').1)
  have hne : mOf c (c.B i) ≠ 0 := fun h => l7_final c hH i h
  omega

end CqCover

#print axioms CqCover.mOf_block_pos
