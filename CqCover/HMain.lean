/-
`Hm_all_m.md`, "Proof of Theorem H": the final assembly.

  Let c be the largest of A, B, C (for q ≥ 3), or of A, B, C_3, C_4 (for q = 2).  By the three
  ranges, M(x) - e(x)^2 ≤ c·e(x) for every point x.  Summing over x and using (1), R' ≤ c·E'.
  But E' > 0 and, by the Lemma, R' > c·E'.  This contradiction shows that b = X^2+X+q^3+q^2 blocks
  do not suffice, and a smaller cover could be enlarged to this size.

Contents (everything is proved; the file rests on the lemmas of the other `H*.lean` files):
  * `hLocal_bound_ge3`, `hLocal_bound_two`: `M(x) - e(x)^2 ≤ c·e(x)` (valid for `m ≥ 3`);
  * `hConfig_false_of_ineq`: no configuration exists, GIVEN the inequalities `A·E' < R'` etc. as
    hypotheses (valid for `m ≥ 3`; this is the statement a later treatment of `m = 3` can reuse);
  * `hConfig_false`: no configuration exists for `m ≥ 4` (inequalities from `HIneq.lean`);
  * `hLower_bound_of_no_config`: padding (a cover with at most `b` members is padded to an indexed
    family of exactly `b` blocks by repeating a block; no new subspaces are needed), `m ≥ 3`;
  * `hCoverSizes_nonempty`: the set of all `(2m-2)`-dimensional subspaces is a finite line cover,
    so `coveringNumber` is the infimum of a nonempty set (`sInf ∅ = 0` would make the bound
    false), `m ≥ 3`;
  * `hypothesisH_of_no_config`: (H_m) from the non-existence of a configuration, `m ≥ 3`;
  * `hypothesisH_of_four_le`: the target.
-/
import Mathlib
import CqCover.Spec
import CqCover.HSetup
import CqCover.HDegree
import CqCover.HPairs
import CqCover.HRanges
import CqCover.HIneq

open Module

namespace CqCover

section Assembly

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- The three ranges (a), (b), (c): `M(x) - e(x)^2 ≤ max(A, B, C)·e(x)` for every point.  (True
for every `q`; the note uses it for `q ≥ 3`, where `C·E' < R'`.) -/
theorem hLocal_bound_ge3 (c : HConfig K V ι m) (P : Submodule K V)
    (hP : finrank K P = 1) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤
      max (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
        (hConstC (Fintype.card K) m)) * (hExc c P : ℚ) := by
  have he := hExc_nonneg c P hP
  have he' : (0 : ℚ) ≤ (hExc c P : ℚ) := by exact_mod_cast he
  set cc := max (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
    (hConstC (Fintype.card K) m)) with hcc
  have hA : hConstA (Fintype.card K) m ≤ cc := le_max_left _ _
  have hB : hConstB (Fintype.card K) m ≤ cc := (le_max_left _ _).trans (le_max_right _ _)
  have hC : hConstC (Fintype.card K) m ≤ cc := (le_max_right _ _).trans (le_max_right _ _)
  by_cases h0 : hExc c P = 0
  · have h := hRange_zero c P hP h0
    rw [h0]
    simpa using h
  by_cases h1 : hExc c P ≤ (Fintype.card K : ℤ) - 1
  · exact (hRange_a c P hP (by omega) h1).trans (mul_le_mul_of_nonneg_right hA he')
  by_cases h2 : hExc c P = (Fintype.card K : ℤ)
  · exact (hRange_b c P hP h2).trans (mul_le_mul_of_nonneg_right hB he')
  · exact (hRange_c c P (by omega)).trans (mul_le_mul_of_nonneg_right hC he')

/-- The ranges for `q = 2`: `M(x) - e(x)^2 ≤ max(A, B, C_3, C_4)·e(x)` for every point. -/
theorem hLocal_bound_two (c : HConfig K V ι m) (hq : Fintype.card K = 2) (P : Submodule K V)
    (hP : finrank K P = 1) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤
      max (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
        (max (hConstC3 (Fintype.card K) m) (hConstC4 (Fintype.card K) m))) * (hExc c P : ℚ) := by
  have he := hExc_nonneg c P hP
  have he' : (0 : ℚ) ≤ (hExc c P : ℚ) := by exact_mod_cast he
  set cc := max (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
    (max (hConstC3 (Fintype.card K) m) (hConstC4 (Fintype.card K) m))) with hcc
  have hA : hConstA (Fintype.card K) m ≤ cc := le_max_left _ _
  have hB : hConstB (Fintype.card K) m ≤ cc := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : hConstC3 (Fintype.card K) m ≤ cc :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC4 : hConstC4 (Fintype.card K) m ≤ cc :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hqz : (Fintype.card K : ℤ) = 2 := by exact_mod_cast hq
  by_cases h0 : hExc c P = 0
  · have h := hRange_zero c P hP h0
    rw [h0]
    simpa using h
  by_cases h1 : hExc c P = 1
  · exact (hRange_a c P hP (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right hA he')
  by_cases h2 : hExc c P = 2
  · exact (hRange_b c P hP (by omega)).trans (mul_le_mul_of_nonneg_right hB he')
  by_cases h3 : hExc c P = 3
  · exact (hRange_c3 c P hP hq h3).trans (mul_le_mul_of_nonneg_right hC3 he')
  · exact (hRange_c4 c P (by omega)).trans (mul_le_mul_of_nonneg_right hC4 he')

/-- "Summing over x and using (1), R' ≤ c·E'": if `M(x) - e(x)^2 ≤ cc·e(x)` for every point,
then `R' ≤ cc·E'`. -/
theorem hRp_le_of_local (c : HConfig K V ι m) (cc : ℚ)
    (hloc : ∀ P ∈ points K V, hMsum c P - (hExc c P : ℚ) ^ 2 ≤ cc * (hExc c P : ℚ)) :
    hRp (Fintype.card K) m ≤ cc * hEp (Fintype.card K) m := by
  rw [← hIdentity1 c, ← hExc_sum c, Finset.mul_sum]
  exact Finset.sum_le_sum hloc

/-- No configuration exists as soon as the inequalities between `R'` and `E'` hold for the given
`q` and `m` (they are hypotheses here, so this statement is valid for `m ≥ 3`):
`A·E' < R'` and `B·E' < R'`; `C·E' < R'` if `q ≥ 3`; `C_3·E' < R'` and `C_4·E' < R'` if `q = 2`. -/
theorem hConfig_false_of_ineq (c : HConfig K V ι m)
    (hA : hConstA (Fintype.card K) m * hEp (Fintype.card K) m < hRp (Fintype.card K) m)
    (hB : hConstB (Fintype.card K) m * hEp (Fintype.card K) m < hRp (Fintype.card K) m)
    (hC : 3 ≤ Fintype.card K →
      hConstC (Fintype.card K) m * hEp (Fintype.card K) m < hRp (Fintype.card K) m)
    (hC3 : Fintype.card K = 2 →
      hConstC3 (Fintype.card K) m * hEp (Fintype.card K) m < hRp (Fintype.card K) m)
    (hC4 : Fintype.card K = 2 →
      hConstC4 (Fintype.card K) m * hEp (Fintype.card K) m < hRp (Fintype.card K) m) : False := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rcases Nat.lt_or_ge (Fintype.card K) 3 with hq | hq
  · have hq' : Fintype.card K = 2 := by omega
    have hle := hRp_le_of_local c _
      (fun P hP => hLocal_bound_two c hq' P (mem_points.mp hP))
    have hlt : max (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
        (max (hConstC3 (Fintype.card K) m) (hConstC4 (Fintype.card K) m))) *
          hEp (Fintype.card K) m < hRp (Fintype.card K) m := by
      rcases max_choice (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
        (max (hConstC3 (Fintype.card K) m) (hConstC4 (Fintype.card K) m))) with h | h
      · rw [h]
        exact hA
      · rw [h]
        rcases max_choice (hConstB (Fintype.card K) m)
          (max (hConstC3 (Fintype.card K) m) (hConstC4 (Fintype.card K) m)) with h | h
        · rw [h]
          exact hB
        · rw [h]
          rcases max_choice (hConstC3 (Fintype.card K) m) (hConstC4 (Fintype.card K) m)
            with h | h
          · rw [h]
            exact hC3 hq'
          · rw [h]
            exact hC4 hq'
    exact absurd hle (not_le.mpr hlt)
  · have hle := hRp_le_of_local c _
      (fun P hP => hLocal_bound_ge3 c P (mem_points.mp hP))
    have hlt : max (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
        (hConstC (Fintype.card K) m)) * hEp (Fintype.card K) m < hRp (Fintype.card K) m := by
      rcases max_choice (hConstA (Fintype.card K) m) (max (hConstB (Fintype.card K) m)
        (hConstC (Fintype.card K) m)) with h | h
      · rw [h]
        exact hA
      · rw [h]
        rcases max_choice (hConstB (Fintype.card K) m) (hConstC (Fintype.card K) m) with h | h
        · rw [h]
          exact hB
        · rw [h]
          exact hC hq
    exact absurd hle (not_le.mpr hlt)

/-- **Theorem H, core**: for `m ≥ 4` there is no configuration (an indexed family of exactly
`b = q^(2m) + q^m + q^3 + q^2` blocks, repetitions allowed, covering all lines). -/
theorem hConfig_false (c : HConfig K V ι m) (hm : 4 ≤ m) : False := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  exact hConfig_false_of_ineq c (hIneq_A _ m hq2 hm) (hIneq_B _ m hq2 hm)
    (fun hq => hIneq_C _ m hq hm) (fun hq => hIneq_C3 _ m hq hm) (fun hq => hIneq_C4 _ m hq hm)

/-- A subspace `Y` lies in a subspace of every dimension `j` with `dim Y ≤ j ≤ dim V`. -/
theorem hExists_ge_finrank (Y : Submodule K V) (j : ℕ) (h1 : finrank K Y ≤ j)
    (h2 : j ≤ finrank K V) : ∃ F : Submodule K V, Y ≤ F ∧ finrank K F = j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
  induction k generalizing j with
  | zero => exact ⟨⊤, le_top, by rw [finrank_top]; omega⟩
  | succ k ih =>
    obtain ⟨F, hYF, hF⟩ := ih (j + 1) (by omega) (by omega) (by omega)
    obtain ⟨X, hX, hYX, -⟩ := exists_hyperplane_between hYF (by omega)
    exact ⟨X, hYX, by omega⟩

end Assembly

/-- Padding (`m ≥ 3`): if there is no configuration on `K^(3m-2)`, every finite line cover of
`K^(3m-2)` by `(2m-2)`-dimensional subspaces has at least `q^(2m) + q^m + q^3 + q^2 + 1` members.
A cover with at most `b = q^(2m)+q^m+q^3+q^2` members is padded to exactly `b` indices by
repeating one of its blocks. -/
theorem hLower_bound_of_no_config (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m)
    (hno : ∀ (ι : Type) [Fintype ι], HConfig K (Fin (3 * m - 2) → K) ι m → False)
    (D : Finset (Submodule K (Fin (3 * m - 2) → K)))
    (hD : IsLineCover K (2 * m - 2) (D : Set (Submodule K (Fin (3 * m - 2) → K)))) :
    Fintype.card K ^ (2 * m) + Fintype.card K ^ m + Fintype.card K ^ 3 + Fintype.card K ^ 2 + 1 ≤
      D.card := by
  classical
  by_contra hlt
  have hlt' : D.card ≤ hBlocks (Fintype.card K) m := by
    unfold hBlocks
    omega
  have hV : finrank K (Fin (3 * m - 2) → K) = 3 * m - 2 := Module.finrank_fin_fun K
  -- a line exists, so `D` is nonempty
  obtain ⟨L, -, hL⟩ := hExists_ge_finrank (⊥ : Submodule K (Fin (3 * m - 2) → K)) 2
    (by rw [finrank_bot]; omega) (by rw [hV]; omega)
  obtain ⟨B₀, hB₀, -⟩ := hD.cover L hL
  refine hno (↥D ⊕ Fin (hBlocks (Fintype.card K) m - D.card))
    ⟨Sum.elim (fun d => d.1) (fun _ => B₀), hm, hV, ?_, ?_, ?_⟩
  · rintro (d | j)
    · exact hD.dim d.1 (Finset.mem_coe.mpr d.2)
    · exact hD.dim B₀ hB₀
  · intro L' hL'
    obtain ⟨B, hB, hLB⟩ := hD.cover L' hL'
    exact ⟨Sum.inl ⟨B, Finset.mem_coe.mp hB⟩, hLB⟩
  · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega

/-- There is a finite line cover of `K^(3m-2)` by `(2m-2)`-dimensional subspaces (all of them),
so `coveringNumber K (3m-2) (2m-2)` is the infimum of a nonempty set. -/
theorem hCoverSizes_nonempty (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m) :
    (coverSizes K (3 * m - 2) (2 * m - 2)).Nonempty := by
  classical
  have hV : finrank K (Fin (3 * m - 2) → K) = 3 * m - 2 := Module.finrank_fin_fun K
  refine ⟨_, (Finset.univ.filter
    (fun B : Submodule K (Fin (3 * m - 2) → K) => finrank K B = 2 * m - 2)), ⟨?_, ?_⟩, rfl⟩
  · intro B hB
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  · intro L hL
    obtain ⟨F, hLF, hF⟩ := hExists_ge_finrank L (2 * m - 2) (by omega) (by rw [hV]; omega)
    exact ⟨F, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩), hLF⟩

/-- (H_m) follows from the non-existence of a configuration on `K^(3m-2)` (`m ≥ 3`; reusable for
`m = 3`). -/
theorem hypothesisH_of_no_config (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 3 ≤ m)
    (hno : ∀ (ι : Type) [Fintype ι], HConfig K (Fin (3 * m - 2) → K) ι m → False) :
    HypothesisH K m := by
  unfold HypothesisH coveringNumber
  refine le_csInf (hCoverSizes_nonempty K m hm) ?_
  rintro b ⟨D, hD, rfl⟩
  exact hLower_bound_of_no_config K m hm hno D hD

/-- **Theorem H** (`Hm_all_m.md`): the hypothesis (H_m) holds for every finite field and every
`m ≥ 4`:  `C_q(3m-2, 2m-2, 2) ≥ q^(2m) + q^m + q^3 + q^2 + 1`. -/
theorem hypothesisH_of_four_le (K : Type) [Field K] [Fintype K] (m : ℕ) (hm : 4 ≤ m) :
    HypothesisH K m :=
  hypothesisH_of_no_config K m (by omega) (fun _ _ c => hConfig_false c hm)

end CqCover

#print axioms CqCover.hConfig_false_of_ineq
#print axioms CqCover.hypothesisH_of_four_le
