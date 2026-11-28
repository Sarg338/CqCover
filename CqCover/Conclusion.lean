/-
The lower bound of Part 1 of `Cq_family_general_m.md`, assembled:

  * `config_false`: the setting of Part 1 (b* - 1 blocks covering all lines) is contradictory under
    (H_m)  (§9, `Section9.lean`, with Lemma 7 supplied here);
  * `lower_bound_of_config`: hence every finite cover has at least b* members (`Padding.lean`).
-/
import Mathlib
import CqCover.Lemma7
import CqCover.Section9
import CqCover.Padding

open Module

namespace CqCover

/-- §9: under (H_m) there is no configuration with `b* - 1` blocks. -/
theorem config_false {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ} (c : Config K V ι m)
    (hH : HypothesisH K m) : False :=
  config_false_of_pos c hH (mOf_block_pos c hH)

/-- The lower bound for covers given as finite sets. -/
theorem lower_bound_of_config (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m)
    (hH : HypothesisH K m) (D : Finset (Submodule K (Fin (3 * m - 1) → K)))
    (hD : IsLineCover K (2 * m - 1) (D : Set (Submodule K (Fin (3 * m - 1) → K)))) :
    bStar (Fintype.card K) m ≤ D.card :=
  lower_bound_of_no_config K m hm (fun _ _ c => config_false c hH) D hD

end CqCover
