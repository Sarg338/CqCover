/-
The quantities of Part 1 of `Cq_family_general_m.md`, for a configuration `c : Config K V ι m`.
All sums are taken in `ℤ`, so no natural subtraction occurs.  `q = Fintype.card K`.

  note            here
  deg(x)          `deg c.B P`
  e(x)            `exc c P      = deg(x) - (q^m + 1)`
  e(S)            `excOn c S    = Σ of e over the points of S`      (so E = `excOn c ⊤`)
  t_H             `tIn c H      = number of blocks inside H`
  u_H             `uOf c H      = t_H - q`
  m_W             `mOf c W      = Σ of u_H over the hyperplanes H ⊇ W`
-/
import Mathlib
import CqCover.Setup
import CqCover.Lemma1

open Module

namespace CqCover

/-- The subspaces of a finite-dimensional space over a finite field form a finite type. -/
noncomputable instance instFintypeSubmodule (K : Type*) [Field K] [Fintype K] (V : Type*)
    [AddCommGroup V] [Module K V] [Module.Finite K V] : Fintype (Submodule K V) :=
  @Fintype.ofFinite _ (finite_submodule K V)

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

open Classical in
/-- The points (1-dimensional subspaces) of `V`. -/
noncomputable def points (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V]
    [Module K V] [Module.Finite K V] : Finset (Submodule K V) :=
  Finset.univ.filter (fun P => finrank K P = 1)

open Classical in
/-- The hyperplanes of `V`. -/
noncomputable def hyperplanes (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V]
    [Module K V] [Module.Finite K V] : Finset (Submodule K V) :=
  Finset.univ.filter (fun H => finrank K H + 1 = finrank K V)

/-- The excess `e(x) = deg(x) - (q^m + 1)` of a point (an integer; it is `≥ 0` by Lemma 1). -/
noncomputable def exc (c : Config K V ι m) (P : Submodule K V) : ℤ :=
  (deg c.B P : ℤ) - ((Fintype.card K : ℤ) ^ m + 1)

open Classical in
/-- `e(S)`: the sum of the excess over the points of the subspace `S`. -/
noncomputable def excOn (c : Config K V ι m) (S : Submodule K V) : ℤ :=
  ∑ P ∈ (points K V).filter (fun P => P ≤ S), exc c P

/-- `t_H`: the number of blocks inside `H`. -/
noncomputable def tIn (c : Config K V ι m) (H : Submodule K V) : ℕ :=
  Nat.card {i : ι // c.B i ≤ H}

/-- `u_H = t_H - q`. -/
noncomputable def uOf (c : Config K V ι m) (H : Submodule K V) : ℤ :=
  (tIn c H : ℤ) - (Fintype.card K : ℤ)

open Classical in
/-- `m_W`: the sum of `u_H` over the hyperplanes `H` containing `W`. -/
noncomputable def mOf (c : Config K V ι m) (W : Submodule K V) : ℤ :=
  ∑ H ∈ (hyperplanes K V).filter (fun H => W ≤ H), uOf c H

end CqCover
