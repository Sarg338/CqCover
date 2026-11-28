/-
The global count of Theorem A (Part A of `C2_8_5_2_equals_79.md`) and the final arithmetic.

With `b = |D|`, `N_k` the number of ordered pairs of different blocks meeting in dimension `k`,
`d(x) = deg(x)`, and sums over the 127 points `x`:

  Σ d(x) = 15 b,                         Σ d(x)(d(x) - 1) = N_1 + 3 N_2 + 7 N_3,
  N_1 + N_2 + N_3 = b (b - 1),           Σ p(x) = 3 N_2,     Σ s(x) = 7 N_3.

Summing the local bound `14 p + 18 s + 4959 ≤ 21 d (d - 1) + 383 d` gives
`629793 ≤ 21 b (b - 1) + 5745 b`, i.e. the note's `21 b^2 + 5724 b ≥ 629793`, false for `b ≤ 84`.
Everything is in natural numbers; no division occurs.
-/
import Mathlib
import CqCover.TheoremAAux3

open Module Finset

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V]

/-- The global inequality of Theorem A: `629793 ≤ 21 b (b - 1) + 5745 b`. -/
theorem ta_global (hq : Fintype.card K = 2) (hV : finrank K V = 7)
    (D : Finset (Submodule K V)) (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) :
    629793 ≤ 21 * (D.card * (D.card - 1)) + 5745 * D.card := by
  classical
  obtain ⟨-, t1, t2, t3, t4, -, -, t7⟩ := ta_theta_two
  -- the 127 points
  have hPcard : (ta_up (⊥ : Submodule K V)).card = 127 := by
    rw [ta_card_up, hq, hV, finrank_bot, Nat.sub_zero, t7]
  -- Σ deg = 15 b
  have hdeg : ∑ x ∈ ta_up (⊥ : Submodule K V), (ta_thr D x).card = D.card * 15 := by
    have h := ta_star_sum D hdim ⊥
    rwa [ta_thr_bot, hq, finrank_bot, Nat.sub_zero, t4] at h
  -- Σ deg (deg - 1) = N_1 + 3 N_2 + 7 N_3
  have hpairs : ∑ x ∈ ta_up (⊥ : Submodule K V), (ta_thr D x).card * ((ta_thr D x).card - 1) =
      (ta_pairs D 1).card + 3 * (ta_pairs D 2).card + 7 * (ta_pairs D 3).card := by
    have h := ta_star_pairs D ⊥
    have hcls : ∑ p ∈ D.offDiag, theta 2 (finrank K (p.1 ⊓ p.2 : Submodule K V) - 0) =
        theta 2 1 * (ta_pairs D 1).card + theta 2 2 * (ta_pairs D 2).card +
          theta 2 3 * (ta_pairs D 3).card :=
      ta_sum_pairs hV D hdim (fun k => theta 2 (k - 0))
    rw [ta_thr_bot, hq, finrank_bot, hcls, t1, t2, t3, one_mul] at h
    exact h
  -- N_1 + N_2 + N_3 = b (b - 1)
  have hN := ta_card_pairs hV D hdim
  -- Σ p = 3 N_2, Σ s = 7 N_3
  have hp := ta_sum_pairs_points D 2
  rw [hq, t2] at hp
  have hs := ta_sum_pairs_points D 3
  rw [hq, t3] at hs
  -- sum of the local bounds
  have hloc := Finset.sum_le_sum (s := ta_up (⊥ : Submodule K V))
    (f := fun x => 14 * (ta_pairs (ta_thr D x) 2).card + 18 * (ta_pairs (ta_thr D x) 3).card
      + 4959)
    (g := fun x => 21 * ((ta_thr D x).card * ((ta_thr D x).card - 1)) + 383 * (ta_thr D x).card)
    (fun x hx => ta_local_bound hq hV hdim hcov (ta_mem_up_bot.mp hx))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hPcard,
    hdeg, hpairs, hp, hs] at hloc
  omega

/-- Theorem A in the abstract setting: a line cover of a 7-dimensional space over the field with
two elements by 4-dimensional subspaces has at least 85 members. -/
theorem ta_bound (hq : Fintype.card K = 2) (hV : finrank K V = 7)
    (D : Finset (Submodule K V)) (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) : 85 ≤ D.card := by
  have h := ta_global hq hV D hdim hcov
  by_contra hlt
  have h84 : D.card ≤ 84 := by omega
  have hmul : D.card * (D.card - 1) ≤ 84 * 83 := Nat.mul_le_mul h84 (by omega)
  omega

/-- The set of all 4-dimensional subspaces of `K^7` is a line cover, so `coverSizes K 7 4` is not
empty. -/
theorem ta_coverSizes_nonempty (K : Type*) [Field K] [Fintype K] :
    (coverSizes K 7 4).Nonempty := by
  classical
  have hV : finrank K (Fin 7 → K) = 7 := Module.finrank_fin_fun K
  refine ⟨_, Finset.univ.filter (fun B : Submodule K (Fin 7 → K) => finrank K B = 4),
    ⟨?_, ?_⟩, rfl⟩
  · intro B hB
    simpa using hB
  · intro L hL
    obtain ⟨X6, h6, hL6, -⟩ := exists_hyperplane_between (le_top : L ≤ ⊤)
      (by rw [finrank_top, hV, hL]; norm_num)
    rw [finrank_top, hV] at h6
    obtain ⟨X5, h5, hL5, -⟩ := exists_hyperplane_between hL6 (by omega)
    obtain ⟨X4, h4, hL4, -⟩ := exists_hyperplane_between hL5 (by omega)
    refine ⟨X4, ?_, hL4⟩
    have h4' : finrank K X4 = 4 := by omega
    simpa using h4'

end CqCover
