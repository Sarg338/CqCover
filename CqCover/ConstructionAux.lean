/-
Auxiliary lemmas for the one-section construction (`CqCover/Construction.lean`).

  * `con_transport`: a line cover of a subspace `H` of dimension `n`, given by DIFFERENT subspaces
    of `V` below `H`, gives a line cover of `K^n` with the same number of members;
  * `con_core`: the `K`-linear heart of the construction.  From a family `𝓑` of `2m`-dimensional
    subspaces of a `3m`-dimensional space that contains every line and whose members meet pairwise
    in dimension `m`, it builds a hyperplane `S` and a line cover of `S` by `|𝓑| - 1 + θ_2`
    subspaces of dimension `2m - 1`;
  * `con_spread`: the family `𝓑` itself: the `L`-hyperplanes of a 3-dimensional `L`-space, `L` an
    extension of `K` of degree `m`, viewed as `K`-subspaces.
-/
import Mathlib
import CqCover.Spec
import CqCover.Theta
import CqCover.Count
import CqCover.Part1Defs
import CqCover.Lemma2Aux

open Module

namespace CqCover

/-! ### Transport to `K^n` with the exact number of members -/

/-- Transport of a line cover, with the exact count.  Let `H` be a subspace of dimension `n` and
`S` a finite set of `k`-dimensional subspaces of `V`, all inside `H`, such that every line inside
`H` lies in a member of `S`.  Then `K^n` has a line cover by exactly `|S|` subspaces of dimension
`k`. -/
theorem con_transport {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {H : Submodule K V} {n k : ℕ} (hn : finrank K H = n)
    (S : Finset (Submodule K V)) (hle : ∀ X ∈ S, X ≤ H) (hdim : ∀ X ∈ S, finrank K X = k)
    (hcov : ∀ L : Submodule K V, L ≤ H → finrank K L = 2 → ∃ X ∈ S, L ≤ X) :
    S.card ∈ coverSizes K n k := by
  classical
  let e : H ≃ₗ[K] (Fin n → K) := (Module.finBasisOfFinrankEq K H hn).equivFun
  let f : Submodule K V → Submodule K (Fin n → K) :=
    fun X => (X.comap H.subtype).map (e : H →ₗ[K] (Fin n → K))
  have hinj : Set.InjOn f (S : Set (Submodule K V)) := by
    intro X hX Y hY hXY
    have h1 : X.comap H.subtype = Y.comap H.subtype :=
      Submodule.map_injective_of_injective (f := (e : H →ₗ[K] (Fin n → K))) e.injective hXY
    have h2 := congrArg (Submodule.map H.subtype) h1
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right (hle X hX), inf_of_le_right (hle Y hY)] at h2
    exact h2
  refine ⟨S.image f, ⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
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

/-! ### The `K`-linear core -/

/-- The core of the one-section construction, over `K` alone.  Let `V` have dimension `3m`
(`m ≥ 2`) and let `𝓑` be a set of `2m`-dimensional subspaces, any two of which meet in dimension
`m`, such that every line lies in a member.  Fix `B₀ ∈ 𝓑`.  Then there are a hyperplane `S ⊇ B₀`
and a set `D` of `|𝓑| - 1 + (q^2 + q + 1)` subspaces of `S` of dimension `2m - 1` such that every
line of `S` lies in a member of `D`. -/
theorem con_core {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {m : ℕ} (hm : 2 ≤ m) (hV : finrank K V = 3 * m)
    (𝓑 : Finset (Submodule K V)) (B₀ : Submodule K V) (hB₀ : B₀ ∈ 𝓑)
    (hdim : ∀ B ∈ 𝓑, finrank K B = 2 * m)
    (hmeet : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → finrank K (B ⊓ B' : Submodule K V) = m)
    (hcov : ∀ U : Submodule K V, finrank K U = 2 → ∃ B ∈ 𝓑, U ≤ B) :
    ∃ (S : Submodule K V) (D : Finset (Submodule K V)),
      finrank K S + 1 = 3 * m ∧ (∀ X ∈ D, X ≤ S) ∧ (∀ X ∈ D, finrank K X + 1 = 2 * m) ∧
      (∀ U : Submodule K V, U ≤ S → finrank K U = 2 → ∃ X ∈ D, U ≤ X) ∧
      D.card + 1 = 𝓑.card + theta (Fintype.card K) 3 := by
  classical
  -- the hyperplane `S` through `B₀`
  obtain ⟨S, hS, hB₀S, -⟩ := exists_hyperplane_between (le_top : B₀ ≤ ⊤)
    (by rw [finrank_top, hdim B₀ hB₀, hV]; omega)
  rw [finrank_top] at hS
  -- no other member of `𝓑` lies in `S`
  have hnot : ∀ B ∈ 𝓑, B ≠ B₀ → ¬ B ≤ S := by
    intro B hB hne hle
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq B B₀
    have h2 := hmeet B hB B₀ hB₀ hne
    have h3 : finrank K (B ⊔ B₀ : Submodule K V) ≤ finrank K S :=
      Submodule.finrank_mono (sup_le hle hB₀S)
    rw [hdim B hB, hdim B₀ hB₀, h2] at h1
    omega
  have hsec : ∀ B ∈ 𝓑, B ≠ B₀ → finrank K (B ⊓ S : Submodule K V) + 1 = 2 * m := by
    intro B hB hne
    rw [finrank_inf_hyperplane hS (hnot B hB hne), hdim B hB]
  -- a section is too large to lie in two members of `𝓑`
  have hsec_le : ∀ B ∈ 𝓑, B ≠ B₀ → ∀ B' ∈ 𝓑, B ≠ B' → ¬ (B ⊓ S ≤ B') := by
    intro B hB hne B' hB' hne' hle
    have h1 := hsec B hB hne
    have h2 := hmeet B hB B' hB' hne'
    have h3 : finrank K (B ⊓ S : Submodule K V) ≤ finrank K (B ⊓ B' : Submodule K V) :=
      Submodule.finrank_mono (le_inf inf_le_left hle)
    omega
  -- the subspace `W` of `B₀` of dimension `2m - 3` and the hyperplanes of `B₀` through it
  obtain ⟨W, hW, hWd⟩ := exists_le_finrank_add_eq B₀ 3 (by rw [hdim B₀ hB₀]; omega)
  let 𝓧 : Finset (Submodule K V) :=
    Finset.univ.filter (fun X => finrank K X + 1 = finrank K B₀ ∧ W ≤ X ∧ X ≤ B₀)
  have h𝓧 : 𝓧.card = theta (Fintype.card K) 3 := by
    have key := card_hyperplanes_between hW
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at key
    rw [show finrank K B₀ - finrank K W = 3 by omega] at key
    rw [← key]
  have hmem𝓧 : ∀ X, X ∈ 𝓧 ↔ finrank K X + 1 = finrank K B₀ ∧ W ≤ X ∧ X ≤ B₀ := by
    intro X
    simp [𝓧]
  let 𝓢 : Finset (Submodule K V) := (𝓑.erase B₀).image (fun B => B ⊓ S)
  have hinj : Set.InjOn (fun B : Submodule K V => B ⊓ S) (𝓑.erase B₀ : Set (Submodule K V)) := by
    intro B hB B' hB' hBB'
    obtain ⟨hne, hB⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hB)
    obtain ⟨-, hB'⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hB')
    by_contra hne'
    refine hsec_le B hB hne B' hB' hne' ?_
    have h : B ⊓ S = B' ⊓ S := hBB'
    rw [h]
    exact inf_le_left
  have h𝓢 : 𝓢.card + 1 = 𝓑.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hB₀]
    have := Finset.card_pos.mpr ⟨B₀, hB₀⟩
    omega
  have hdisj : Disjoint 𝓢 𝓧 := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hne, hB⟩ := Finset.mem_erase.mp hB
    exact hsec_le B hB hne B₀ hB₀ hne ((hmem𝓧 _).mp hX').2.2
  refine ⟨S, 𝓢 ∪ 𝓧, by omega, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hX
      exact inf_le_right
    · exact ((hmem𝓧 X).mp hX).2.2.trans hB₀S
  · intro X hX
    rcases Finset.mem_union.mp hX with hX | hX
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hne, hB⟩ := Finset.mem_erase.mp hB
      exact hsec B hB hne
    · rw [((hmem𝓧 X).mp hX).1, hdim B₀ hB₀]
  · intro U hUS hU
    obtain ⟨B, hB, hUB⟩ := hcov U hU
    by_cases hne : B = B₀
    · subst hne
      have h1 : finrank K (U ⊔ W : Submodule K V) ≤ finrank K U + finrank K W :=
        Submodule.finrank_add_le_finrank_add_finrank U W
      obtain ⟨X, hX, hUWX, hXB⟩ := exists_hyperplane_between (sup_le hUB hW) (by omega)
      exact ⟨X, Finset.mem_union_right _ ((hmem𝓧 X).mpr ⟨hX, le_sup_right.trans hUWX, hXB⟩),
        le_sup_left.trans hUWX⟩
    · exact ⟨B ⊓ S, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hB⟩)), le_inf hUB hUS⟩
  · rw [Finset.card_union_of_disjoint hdisj, h𝓧]
    omega

end CqCover
