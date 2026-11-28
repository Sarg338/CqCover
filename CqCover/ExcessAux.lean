/-
Auxiliary lemmas for `Excess.lean`: the points of a subspace as a `Finset`, sums of `deg` over a
set of subspaces, the excess of a subspace in terms of θ, and the θ identity behind the value
of E.
-/
import Mathlib
import CqCover.Part1Defs

open Module

namespace CqCover

/-- `(q^m + 1) θ_(3m-2) = (q^(2m) + q^m + q) θ_(2m-2) + 1` of the note, in the present indexing. -/
theorem theta_excess_identity (q m : ℕ) (hm : 1 ≤ m) :
    (q ^ m + 1) * theta q (3 * m - 1) = (q ^ (2 * m) + q ^ m + q) * theta q (2 * m - 1) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := theta_add q (1 + k) (2 * k + 1)
  have h2 := theta_add q k (1 + k)
  have h3 := theta_succ' q k
  rw [show 3 * (1 + k) - 1 = 1 + k + (2 * k + 1) by omega,
    show 2 * (1 + k) - 1 = 2 * k + 1 by omega, h1,
    show 2 * k + 1 = k + (1 + k) by omega, h2, show 1 + k = k + 1 by omega, h3]
  ring

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

theorem mem_points {P : Submodule K V} : P ∈ points K V ↔ finrank K P = 1 := by
  simp [points]

open Classical in
/-- The number of points of `V` inside the subspace `W`. -/
theorem card_points_filter_le (W : Submodule K V) :
    ((points K V).filter (fun P => P ≤ W)).card = theta (Fintype.card K) (finrank K W) := by
  rw [← card_points W, Nat.card_eq_fintype_card, Fintype.card_subtype, points,
    Finset.filter_filter]

/-- The number of points of `V`. -/
theorem card_points_univ : (points K V).card = theta (Fintype.card K) (finrank K V) := by
  classical
  have h := card_points_filter_le (⊤ : Submodule K V)
  rw [finrank_top] at h
  rw [← h]
  congr 1
  exact (Finset.filter_true_of_mem fun L _ => le_top).symm

omit [Fintype K] [Module.Finite K V] in
open Classical in
/-- Double count: the sum of `deg` over a finite set `s` of subspaces is the number of pairs
(block index `i`, member of `s` inside `B i`). -/
theorem sum_deg_eq (B : ι → Submodule K V) (s : Finset (Submodule K V)) :
    ∑ P ∈ s, deg B P = ∑ i, (s.filter (fun P => P ≤ B i)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := s) (t := (Finset.univ : Finset ι)) (r := fun P i => P ≤ B i)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun P _ => deg_eq_card B P

open Classical in
/-- The excess of a subspace `S`:
`e(S) = Σ_i (number of points of S ⊓ B i) - (q^m + 1) (number of points of S)`. -/
theorem excOn_eq (c : Config K V ι m) (S : Submodule K V) :
    excOn c S = ∑ i, (theta (Fintype.card K) (finrank K (S ⊓ c.B i : Submodule K V)) : ℤ)
      - ((Fintype.card K : ℤ) ^ m + 1) * (theta (Fintype.card K) (finrank K S) : ℤ) := by
  unfold excOn exc
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum, sum_deg_eq, card_points_filter_le,
    nsmul_eq_mul, Nat.cast_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter, ← card_points_filter_le]
    simp only [le_inf_iff]
  · ring

omit [Module.Finite K V] in
/-- `exc c P = 0` says `deg = q^m + 1`. -/
theorem deg_of_exc_eq_zero {c : Config K V ι m} {P : Submodule K V} (h : exc c P = 0) :
    deg c.B P = Fintype.card K ^ m + 1 := by
  unfold exc at h
  have h' : (deg c.B P : ℤ) = ((Fintype.card K ^ m + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h'

end CqCover
