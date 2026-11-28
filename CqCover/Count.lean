/-
Counting subspaces of a finite vector space: the three counts every double count of the note
rests on.  With `q = |K|` and `theta q j = 1 + q + ... + q^(j-1)`:

  * a `j`-dimensional subspace has `theta q j` points (1-dimensional subspaces);
  * between `U ≤ W` there are `theta q (dim W - dim U)` subspaces of dimension `dim U + 1`
    (the points of `W / U`);
  * between `U ≤ W` there are `theta q (dim W - dim U)` subspaces of dimension `dim W - 1`
    (the hyperplanes of `W` through `U`).
-/
import Mathlib
import CqCover.Theta

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- A finite-dimensional space over a finite field is finite. -/
theorem finite_of_fintype_field (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V]
    [Module K V] [Module.Finite K V] : Finite V :=
  Module.finite_of_finite K

/-- A finite-dimensional space over a finite field has finitely many subspaces. -/
theorem finite_submodule (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V]
    [Module K V] [Module.Finite K V] : Finite (Submodule K V) := by
  haveI : Finite V := finite_of_fintype_field K V
  exact Finite.of_injective (fun W : Submodule K V => (W : Set V)) SetLike.coe_injective

/-! ### Helper lemmas and the three bijections -/

omit [Fintype K] in
/-- For `U ≤ L`: `dim (L / U) + dim U = dim L`, where `L / U` is the image of `L` in `V ⧸ U`. -/
theorem finrank_map_mkQ_add_finrank {U L : Submodule K V} (h : U ≤ L) :
    finrank K (L.map U.mkQ) + finrank K U = finrank K L := by
  have key := LinearMap.finrank_range_add_finrank_ker (U.mkQ.comp L.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at key
  exact key

omit [Fintype K] in
/-- For `U ≤ L`: `dim (L / U) = dim L - dim U`. -/
theorem finrank_map_mkQ {U L : Submodule K V} (h : U ≤ L) :
    finrank K (L.map U.mkQ) = finrank K L - finrank K U := by
  have := finrank_map_mkQ_add_finrank h
  omega

omit [Fintype K] [Module.Finite K V] in
/-- The 1-dimensional subspaces of the space `W` are the 1-dimensional subspaces of `V` that lie
in `W` (`Q ↦ Q.map W.subtype`, with inverse `P ↦ P.comap W.subtype`). -/
noncomputable def pointsEquiv (W : Submodule K V) :
    {Q : Submodule K W // finrank K Q = 1} ≃
      {P : Submodule K V // finrank K P = 1 ∧ P ≤ W} where
  toFun Q := ⟨Q.1.map W.subtype,
    (Submodule.finrank_map_subtype_eq W Q.1).trans Q.2, Submodule.map_subtype_le W Q.1⟩
  invFun P := ⟨P.1.comap W.subtype,
    (Submodule.comapSubtypeEquivOfLe P.2.2).finrank_eq.trans P.2.1⟩
  left_inv Q := Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype Q.1)
  right_inv P := Subtype.ext (by
    show (P.1.comap W.subtype).map W.subtype = P.1
    rw [Submodule.map_comap_subtype]
    exact inf_of_le_right P.2.2)

omit [Fintype K] in
/-- The subspaces `L` with `U ≤ L ≤ W` and `dim L = dim U + 1` are the points of `V ⧸ U` that lie
in the image of `W` (`L ↦ L.map U.mkQ`, with inverse `P ↦ P.comap U.mkQ`). -/
noncomputable def coversEquiv {U W : Submodule K V} (h : U ≤ W) :
    {L : Submodule K V // finrank K L = finrank K U + 1 ∧ U ≤ L ∧ L ≤ W} ≃
      {P : Submodule K (V ⧸ U) // finrank K P = 1 ∧ P ≤ W.map U.mkQ} where
  toFun L := ⟨L.1.map U.mkQ, by
      have h1 := finrank_map_mkQ_add_finrank L.2.2.1
      have h2 := L.2.1
      omega, Submodule.map_mono L.2.2.2⟩
  invFun P := ⟨P.1.comap U.mkQ, by
      have h1 := finrank_map_mkQ_add_finrank (Submodule.le_comap_mkQ U P.1)
      rw [Submodule.map_comap_eq_of_surjective U.mkQ_surjective] at h1
      have h2 := P.2.1
      omega, Submodule.le_comap_mkQ U P.1, by
      have h1 := Submodule.comap_mono (f := U.mkQ) P.2.2
      rwa [Submodule.comap_map_mkQ, sup_of_le_right h] at h1⟩
  left_inv L := Subtype.ext (by
    show (L.1.map U.mkQ).comap U.mkQ = L.1
    rw [Submodule.comap_map_mkQ]
    exact sup_of_le_right L.2.2.1)
  right_inv P := Subtype.ext (Submodule.map_comap_eq_of_surjective U.mkQ_surjective P.1)

omit [Fintype K] in
/-- Duality: the hyperplanes `H` of `W` through `U` are the subspaces `L` of the dual space with
`W° ≤ L ≤ U°` and `dim L = dim W° + 1`, where `°` is the annihilator (`H ↦ H°`, with inverse the
coannihilator). -/
noncomputable def hyperplanesEquiv (U W : Submodule K V) :
    {H : Submodule K V // finrank K H + 1 = finrank K W ∧ U ≤ H ∧ H ≤ W} ≃
      {L : Submodule K (Module.Dual K V) //
        finrank K L = finrank K W.dualAnnihilator + 1 ∧
          W.dualAnnihilator ≤ L ∧ L ≤ U.dualAnnihilator} where
  toFun H := ⟨H.1.dualAnnihilator, by
      have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq H.1
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      have h3 := H.2.1
      omega, Submodule.dualAnnihilator_anti H.2.2.2, Submodule.dualAnnihilator_anti H.2.2.1⟩
  invFun L := ⟨L.1.dualCoannihilator, by
      have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq L.1
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      have h3 := L.2.1
      omega, Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp L.2.2.2, by
      have h1 := Submodule.dualCoannihilator_anti L.2.2.1
      rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at h1⟩
  left_inv H := Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv L := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq

/-! ### The three counts -/

/-- The number of points (1-dimensional subspaces) of a subspace `W`. -/
theorem card_points (W : Submodule K V) :
    Nat.card {P : Submodule K V // finrank K P = 1 ∧ P ≤ W} =
      theta (Fintype.card K) (finrank K W) := by
  rw [← Nat.card_congr ((Projectivization.equivSubmodule K W).trans (pointsEquiv W)),
    Projectivization.card_of_finrank K W rfl, Nat.card_eq_fintype_card]
  rfl

/-- The number of subspaces of dimension `dim U + 1` between `U` and `W`. -/
theorem card_covers_between {U W : Submodule K V} (h : U ≤ W) :
    Nat.card {L : Submodule K V // finrank K L = finrank K U + 1 ∧ U ≤ L ∧ L ≤ W} =
      theta (Fintype.card K) (finrank K W - finrank K U) := by
  rw [Nat.card_congr (coversEquiv h), card_points, finrank_map_mkQ h]

/-- The number of subspaces of dimension `dim W - 1` between `U` and `W`. -/
theorem card_hyperplanes_between {U W : Submodule K V} (h : U ≤ W) :
    Nat.card {H : Submodule K V // finrank K H + 1 = finrank K W ∧ U ≤ H ∧ H ≤ W} =
      theta (Fintype.card K) (finrank K W - finrank K U) := by
  rw [Nat.card_congr (hyperplanesEquiv U W),
    card_covers_between (Submodule.dualAnnihilator_anti h)]
  congr 1
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

end CqCover

#print axioms CqCover.card_points
#print axioms CqCover.card_covers_between
#print axioms CqCover.card_hyperplanes_between
