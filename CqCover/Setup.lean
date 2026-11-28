/-
The setting of Part 1 of `Cq_family_general_m.md`.

`V` has dimension `n = 3m-1` over the field `K` with `q` elements; the blocks are an INDEXED family
`B : ι → Submodule K V` of `(2m-1)`-dimensional subspaces such that every line lies in a block, and
there are `b* - 1` of them.  The note takes a set of different blocks; an indexed family allows
repetitions, so that a cover with fewer blocks can be padded by repeating one (decision 3 of
LEAN_STATUS.md).  Part 1 derives a contradiction from this setting together with (H_m).

A point is a 1-dimensional subspace, a line a 2-dimensional subspace.
-/
import Mathlib
import CqCover.Spec
import CqCover.Theta
import CqCover.Count

open Module

namespace CqCover

/-- The setting of Part 1: `b* - 1` blocks of dimension `2m-1` covering the lines of a space of
dimension `3m-1`. -/
structure Config (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V] [Module K V]
    (ι : Type*) [Fintype ι] (m : ℕ) where
  /-- the blocks -/
  B : ι → Submodule K V
  hm : 3 ≤ m
  dimV : finrank K V = 3 * m - 1
  dimB : ∀ i, finrank K (B i) = 2 * m - 1
  cover : ∀ L : Submodule K V, finrank K L = 2 → ∃ i, L ≤ B i
  card : Fintype.card ι + 1 = bStar (Fintype.card K) m

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι]

/-- `deg B P`: the number of blocks through the subspace `P` (used for points: `deg(x)` of the
note; for a line it is `μ(L)`). -/
noncomputable def deg (B : ι → Submodule K V) (P : Submodule K V) : ℕ :=
  Nat.card {i : ι // P ≤ B i}

end CqCover
