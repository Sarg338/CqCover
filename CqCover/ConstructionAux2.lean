/-
The spread-like family of the one-section construction (`CqCover/Construction.lean`).

Let `L` be an extension of `K` of degree `m` and `V` a 3-dimensional `L`-space.  The
`L`-hyperplanes of `V`, viewed as `K`-subspaces, are `θ(q^m, 3) = q^(2m) + q^m + 1` subspaces of
`K`-dimension `2m`; two of them meet in an `L`-line, of `K`-dimension `m`; and every 2-dimensional
`K`-subspace lies in one of them, because its `L`-span has `L`-dimension at most 2.

  * `con_finrank_restrictScalars`: `dim_K H = [L : K] · dim_L H` for an `L`-subspace `H`;
  * `con_spread`: the family;
  * `con_of_extension`: the construction for any extension `L` of `K` of degree `m ≥ 2`.
-/
import Mathlib
import CqCover.Spec
import CqCover.Theta
import CqCover.Count
import CqCover.Part1Defs
import CqCover.Lemma2Aux
import CqCover.ConstructionAux

open Module

namespace CqCover

/-- The `K`-dimension of an `L`-subspace: `dim_K H = [L : K] · dim_L H`. -/
theorem con_finrank_restrictScalars (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]
    (H : Submodule L V) :
    finrank K (H.restrictScalars K) = finrank K L * finrank L H := by
  rw [Module.finrank_mul_finrank K L H]
  rfl

/-- The `L`-hyperplanes of a 3-dimensional `L`-space as `K`-subspaces (`[L : K] = m`): there are
`θ(|L|, 3)` of them, each of `K`-dimension `2m`, any two meet in `K`-dimension `m`, and every
2-dimensional `K`-subspace lies in one of them. -/
theorem con_spread {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]
    [Module.Finite L V] {m : ℕ} (hL : finrank K L = m) (hV : finrank L V = 3) :
    ∃ 𝓑 : Finset (Submodule K V),
      𝓑.card = theta (Fintype.card L) 3 ∧
      (∀ B ∈ 𝓑, finrank K B = 2 * m) ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → finrank K (B ⊓ B' : Submodule K V) = m) ∧
      (∀ U : Submodule K V, finrank K U = 2 → ∃ B ∈ 𝓑, U ≤ B) := by
  classical
  let 𝓗 : Finset (Submodule L V) := Finset.univ.filter (fun H => finrank L H + 1 = finrank L V)
  have hmem : ∀ H, H ∈ 𝓗 ↔ finrank L H = 2 := by
    intro H
    simp only [𝓗, Finset.mem_filter, Finset.mem_univ, true_and, hV]
    omega
  refine ⟨𝓗.image (Submodule.restrictScalars K), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Submodule.restrictScalars_injective K L V)]
    have key := card_hyperplanes_between (K := L) (bot_le : (⊥ : Submodule L V) ≤ ⊤)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, finrank_top, finrank_bot, hV] at key
    rw [← key]
    congr 1
    ext H
    simp [𝓗, hV]
  · intro B hB
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hB
    rw [con_finrank_restrictScalars, hL, (hmem H).mp hH, mul_comm]
  · intro B hB B' hB' hne
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hB'
    have hH2 := (hmem H).mp hH
    have hH'2 := (hmem H').mp hH'
    have hnle : ¬ H ≤ H' := by
      intro hle
      exact hne (congrArg _ (Submodule.eq_of_le_of_finrank_eq hle (by omega)))
    have h1 := finrank_inf_hyperplane (H := H') (B := H) (by omega) hnle
    rw [← Submodule.restrictScalars_inf, con_finrank_restrictScalars, hL,
      show finrank L (H ⊓ H' : Submodule L V) = 1 by omega, mul_one]
  · intro U hU
    have : Module.Finite K U := Module.finite_of_finrank_pos (by omega)
    let b : Basis (Fin 2) K U := Module.finBasisOfFinrankEq K U hU
    let T : Submodule L V := Submodule.span L (Set.range (fun i => (b i : V)))
    have hT : finrank L T ≤ 2 := (finrank_range_le_card _).trans (by simp)
    have hUT : U ≤ T.restrictScalars K := by
      intro u hu
      have h := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span (s := Set.range (fun i => (b i : V))) ⟨i, rfl⟩
    obtain ⟨X, hX, hTX, -⟩ := exists_hyperplane_between (K := L) (le_top : T ≤ ⊤)
      (by rw [finrank_top, hV]; omega)
    rw [finrank_top] at hX
    refine ⟨X.restrictScalars K, Finset.mem_image_of_mem _ ((hmem X).mpr (by omega)), ?_⟩
    exact hUT.trans (fun v hv => hTX hv)

/-- The one-section construction, for any extension `L` of `K` of degree `m ≥ 2`. -/
theorem con_of_extension {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {m : ℕ} (hm : 2 ≤ m) (hL : finrank K L = m) :
    bStar (Fintype.card K) m ∈ coverSizes K (3 * m - 1) (2 * m - 1) := by
  classical
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hcardL : Fintype.card L = Fintype.card K ^ m := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L), hL]
  have hV3 : finrank L (Fin 3 → L) = 3 := by simp
  obtain ⟨𝓑, hcard, hdim, hmeet, hcov⟩ :=
    con_spread (K := K) (L := L) (V := Fin 3 → L) hL hV3
  have hV : finrank K (Fin 3 → L) = 3 * m := by
    rw [← Module.finrank_mul_finrank K L (Fin 3 → L), hL, hV3, mul_comm]
  obtain ⟨B₀, hB₀⟩ : 𝓑.Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; exact theta_pos (by norm_num))
  obtain ⟨S, D, hS, hDS, hDd, hDc, hDcard⟩ := con_core hm hV 𝓑 B₀ hB₀ hdim hmeet hcov
  have key := con_transport (n := 3 * m - 1) (k := 2 * m - 1) (by omega) D hDS
    (fun X hX => by have := hDd X hX; omega) hDc
  have hcount : D.card = bStar (Fintype.card K) m := by
    rw [hcard, hcardL] at hDcard
    have e : (Fintype.card K ^ m) ^ 2 = Fintype.card K ^ (2 * m) := by
      rw [← pow_mul, mul_comm]
    simp only [theta, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      zero_add] at hDcard
    rw [bStar]
    omega
  rw [← hcount]
  exact key

end CqCover
