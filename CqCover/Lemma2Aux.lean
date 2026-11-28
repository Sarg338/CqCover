/-
Auxiliary lemmas for Lemma 2 of `Cq_family_general_m.md` (§2).

  * `finrank_inf_hyperplane`: a subspace not inside a hyperplane meets it in codimension 1;
  * `exists_hyperplane_between`: between `Y ≤ B` with `dim Y < dim B` there is a hyperplane of `B`
    containing `Y`;
  * `exists_le_finrank_add_eq`: a subspace has subspaces of every smaller dimension;
  * `coveringNumber_le_of_cover_in`: a line cover of a subspace `H` of dimension `n` (given by
    subspaces of `V` below `H`) bounds the covering number of `K^n` (transport along a linear
    equivalence `H ≃ K^n`).
-/
import Mathlib
import CqCover.Spec
import CqCover.Theta
import CqCover.Count

open Module

namespace CqCover

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- A subspace `B` not inside the hyperplane `H` meets `H` in a hyperplane of `B`. -/
theorem finrank_inf_hyperplane {H B : Submodule K V} (hH : finrank K H + 1 = finrank K V)
    (hB : ¬ B ≤ H) : finrank K (B ⊓ H : Submodule K V) + 1 = finrank K B := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq B H
  have hlt : H < B ⊔ H := lt_of_le_of_ne le_sup_right (fun h => hB (sup_eq_right.mp h.symm))
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  have h3 := (B ⊔ H).finrank_le
  omega

/-- Between `Y ≤ B` with `dim Y < dim B` there is a hyperplane `X` of `B` containing `Y`. -/
theorem exists_hyperplane_between [Fintype K] {Y B : Submodule K V} (h : Y ≤ B)
    (hlt : finrank K Y < finrank K B) :
    ∃ X : Submodule K V, finrank K X + 1 = finrank K B ∧ Y ≤ X ∧ X ≤ B := by
  have key := card_hyperplanes_between (K := K) h
  have hpos : 0 < theta (Fintype.card K) (finrank K B - finrank K Y) := theta_pos (by omega)
  rw [← key] at hpos
  obtain ⟨⟨X, hX⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨X, hX⟩

/-- A subspace `B` contains a subspace of codimension `j` in `B`, for every `j ≤ dim B`. -/
theorem exists_le_finrank_add_eq [Fintype K] (B : Submodule K V) (j : ℕ)
    (hj : j ≤ finrank K B) :
    ∃ F : Submodule K V, F ≤ B ∧ finrank K F + j = finrank K B := by
  induction j with
  | zero => exact ⟨B, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨F, hF, hFd⟩ := ih (by omega)
    obtain ⟨X, hX, -, hXF⟩ := exists_hyperplane_between (bot_le : (⊥ : Submodule K V) ≤ F)
      (by rw [finrank_bot]; omega)
    exact ⟨X, hXF.trans hF, by omega⟩

/-- Transport of a line cover.  Let `H` be a subspace of dimension `n` and `S` a finite set of
`k`-dimensional subspaces of `V`, all inside `H`, such that every line inside `H` lies in a member
of `S`.  Then `K^n` has a line cover by at most `|S|` subspaces of dimension `k`. -/
theorem coveringNumber_le_of_cover_in {H : Submodule K V} {n k : ℕ} (hn : finrank K H = n)
    (S : Finset (Submodule K V)) (hle : ∀ X ∈ S, X ≤ H) (hdim : ∀ X ∈ S, finrank K X = k)
    (hcov : ∀ L : Submodule K V, L ≤ H → finrank K L = 2 → ∃ X ∈ S, L ≤ X) :
    coveringNumber K n k ≤ S.card := by
  classical
  let e : H ≃ₗ[K] (Fin n → K) := (Module.finBasisOfFinrankEq K H hn).equivFun
  let f : Submodule K V → Submodule K (Fin n → K) :=
    fun X => (X.comap H.subtype).map (e : H →ₗ[K] (Fin n → K))
  have hmem : (S.image f).card ∈ coverSizes K n k := by
    refine ⟨S.image f, ⟨?_, ?_⟩, rfl⟩
    · intro Y hY
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
      show finrank K ((X.comap H.subtype).map (e : H →ₗ[K] (Fin n → K))) = k
      rw [LinearEquiv.finrank_map_eq, (Submodule.comapSubtypeEquivOfLe (hle X hX)).finrank_eq]
      exact hdim X hX
    · intro L hL
      have hL' : finrank K ((L.map (e.symm : (Fin n → K) →ₗ[K] H)).map H.subtype) = 2 := by
        rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
        exact hL
      obtain ⟨X, hX, hLX⟩ := hcov _ (Submodule.map_subtype_le H _) hL'
      refine ⟨f X, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hX), ?_⟩
      intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      apply hLX
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)
  exact (Nat.sInf_le hmem).trans Finset.card_image_le

end CqCover
