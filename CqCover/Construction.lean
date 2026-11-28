/-
The upper bound: the one-section construction (Proposition of the README of the record).

Let `L` be the extension of `K` of degree `m`.  The `L`-hyperplanes of `L^3` are `q^(2m) + q^m + 1`
subspaces of `K`-dimension `2m` containing every `K`-line.  Take a `K`-hyperplane `S` of `L^3` that
contains one of them, `B₀`.  The other `q^(2m) + q^m` meet `S` in dimension `2m - 1`; `B₀` is
replaced by the `q^2 + q + 1` hyperplanes of `B₀` through a fixed subspace of dimension `2m - 3`.
-/
import Mathlib
import CqCover.Spec
import CqCover.Theta
import CqCover.Count
import CqCover.ConstructionAux
import CqCover.ConstructionAux2

open Module

namespace CqCover

/-- The one-section construction: a cover with exactly `b*` members exists. -/
theorem construction (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m) :
    bStar (Fintype.card K) m ∈ coverSizes K (3 * m - 1) (2 * m - 1) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero m := ⟨by omega⟩
  have : Fintype (FiniteField.Extension K p m) := Fintype.ofFinite _
  exact con_of_extension (L := FiniteField.Extension K p m) (by omega)
    (FiniteField.finrank_extension K p m)

end CqCover

#print axioms CqCover.construction
