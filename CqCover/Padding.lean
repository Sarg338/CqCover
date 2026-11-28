/-
From configurations to covers: if no configuration (an indexed family of exactly b* - 1 blocks
covering all lines, repetitions allowed) exists, then every finite cover has at least b* members.
A cover with fewer members is padded to exactly b* - 1 indices by repeating one of its blocks.
-/
import Mathlib
import CqCover.Spec
import CqCover.Setup
import CqCover.Lemma2Aux

open Module

namespace CqCover

/-- If there is no configuration on `K^(3m-1)`, every finite line cover by `(2m-1)`-dimensional
subspaces has at least `b*` members. -/
theorem lower_bound_of_no_config (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m)
    (hno : ∀ (ι : Type) [Fintype ι], Config K (Fin (3 * m - 1) → K) ι m → False)
    (D : Finset (Submodule K (Fin (3 * m - 1) → K)))
    (hD : IsLineCover K (2 * m - 1) (D : Set (Submodule K (Fin (3 * m - 1) → K)))) :
    bStar (Fintype.card K) m ≤ D.card := by
  classical
  by_contra hlt
  have hlt' : D.card < bStar (Fintype.card K) m := not_le.mp hlt
  have hV : finrank K (Fin (3 * m - 1) → K) = 3 * m - 1 := Module.finrank_fin_fun K
  -- a line exists, so `D` is nonempty
  obtain ⟨L, hL⟩ : ∃ L : Submodule K (Fin (3 * m - 1) → K), finrank K L = 2 := by
    obtain ⟨F, -, hF⟩ := exists_le_finrank_add_eq (⊤ : Submodule K (Fin (3 * m - 1) → K))
      (3 * m - 1 - 2) (by rw [finrank_top, hV]; omega)
    refine ⟨F, ?_⟩
    rw [finrank_top, hV] at hF
    omega
  obtain ⟨B₀, hB₀, -⟩ := hD.cover L hL
  refine hno (↥D ⊕ Fin (bStar (Fintype.card K) m - 1 - D.card))
    ⟨Sum.elim (fun d => d.1) (fun _ => B₀), hm, hV, ?_, ?_, ?_⟩
  · rintro (d | j)
    · exact hD.dim d.1 (Finset.mem_coe.mpr d.2)
    · exact hD.dim B₀ hB₀
  · intro L' hL'
    obtain ⟨B, hB, hLB⟩ := hD.cover L' hL'
    exact ⟨Sum.inl ⟨B, Finset.mem_coe.mp hB⟩, hLB⟩
  · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega

end CqCover

#print axioms CqCover.lower_bound_of_no_config
