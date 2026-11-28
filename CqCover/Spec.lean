/-
SPECIFICATION.  This file is the whole trusted statement: definitions and the three target
propositions.  It contains no proofs.  Once audited it is locked (its SHA-256 is recorded in
LEAN_STATUS.md and checked by check.sh); a proof difficulty is never a reason to edit it.

Source: `Cq_family_general_m.md` (Zenodo doi 10.5281/zenodo.24517782).
-/
import Mathlib

open Module

namespace CqCover

/-- `D` covers the lines of `V` by `k`-dimensional subspaces: every member has dimension exactly
`k`, and every 2-dimensional subspace lies in some member. -/
structure IsLineCover (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (k : ℕ)
    (D : Set (Submodule K V)) : Prop where
  dim : ∀ B ∈ D, finrank K B = k
  cover : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B

/-- The sizes of the finite line covers of `K^n` by `k`-dimensional subspaces. -/
def coverSizes (K : Type*) [Field K] (n k : ℕ) : Set ℕ :=
  {b | ∃ D : Finset (Submodule K (Fin n → K)),
    IsLineCover K k (D : Set (Submodule K (Fin n → K))) ∧ D.card = b}

/-- `C_q(n,k,2)`: the least size of a line cover of `K^n` by `k`-dimensional subspaces
(by convention `0` if there is no finite cover). -/
noncomputable def coveringNumber (K : Type*) [Field K] (n k : ℕ) : ℕ := sInf (coverSizes K n k)

/-- `b* = q^(2m) + q^m + q^2 + q + 1`. -/
def bStar (q m : ℕ) : ℕ := q ^ (2 * m) + q ^ m + q ^ 2 + q + 1

/-- (H_m): `C_q(3m-2, 2m-2, 2) ≥ q^(2m) + q^m + q^3 + q^2 + 1`, where `q = |K|`. -/
def HypothesisH (K : Type*) [Field K] [Fintype K] (m : ℕ) : Prop :=
  Fintype.card K ^ (2 * m) + Fintype.card K ^ m + Fintype.card K ^ 3 + Fintype.card K ^ 2 + 1 ≤
    coveringNumber K (3 * m - 2) (2 * m - 2)

/-- **Theorem.** For every finite field `K` and every `m ≥ 3`: if (H_m) holds, then
`C_q(3m-1, 2m-1, 2) = q^(2m) + q^m + q^2 + q + 1`. -/
def FamilyTheorem : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m : ℕ), 3 ≤ m → HypothesisH K m →
    coveringNumber K (3 * m - 1) (2 * m - 1) = bStar (Fintype.card K) m

/-- **Proposition.** (H_m) holds for every finite field and every `m ≥ 3`. -/
def HypothesisHolds : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m : ℕ), 3 ≤ m → HypothesisH K m

/-- **Corollary.** For every finite field `K` and every `m ≥ 3`:
`C_q(3m-1, 2m-1, 2) = q^(2m) + q^m + q^2 + q + 1`, with no hypothesis. -/
def FamilyCorollary : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m : ℕ), 3 ≤ m →
    coveringNumber K (3 * m - 1) (2 * m - 1) = bStar (Fintype.card K) m

end CqCover
