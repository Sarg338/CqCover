/-
Consequence of Lemma 3(b) and Lemma 2: e(x) ≤ q^2 + q - 1 for every point x.
-/
import Mathlib
import CqCover.Excess
import CqCover.Lemma2
import CqCover.Lemma3

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- Lemma 3(b), consequence: `e(x) ≤ q^2 + q - 1` (the sum over the hyperplanes through `x` is
at most the sum over all hyperplanes, because `u_H ≥ 0` by Lemma 2). -/
theorem exc_le (c : Config K V ι m) (hH : HypothesisH K m) (P : Submodule K V)
    (hP : finrank K P = 1) :
    exc c P ≤ (Fintype.card K : ℤ) ^ 2 + (Fintype.card K : ℤ) - 1 := by
  classical
  have hq0 : 0 < (Fintype.card K : ℤ) := by exact_mod_cast Fintype.card_pos
  -- m_x ≤ m_⊥: fewer hyperplanes, and every term is nonnegative
  have hle : mOf c P ≤ mOf c ⊥ := by
    unfold mOf
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro H hH'
      rw [Finset.mem_filter] at hH' ⊢
      exact ⟨hH'.1, bot_le⟩
    · intro H hH' _
      rw [Finset.mem_filter] at hH'
      exact uOf_nonneg c hH H (mem_hyperplanes.mp hH'.1)
  rw [mOf_point c P hP, mOf_bot c] at hle
  have hth : (theta (Fintype.card K) m : ℤ) =
      theta (Fintype.card K) (m - 1) + (Fintype.card K : ℤ) ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := c.hm; omega⟩
    rw [theta_succ]
    push_cast
    simp
  rw [hth] at hle
  have hpos : 0 < (Fintype.card K : ℤ) ^ (m - 1) := pow_pos hq0 _
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_pos hpos (sub_pos.mpr hcon)]

end CqCover

#print axioms CqCover.exc_le
