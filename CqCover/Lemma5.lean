/-
Lemma 5 of `Cq_family_general_m.md` (§5): if an m-space A lies in at least q^m blocks, then
e(x) ≥ q for every point x of A.  ("Blocks" are indices of the family.)

As in `Lemma4.lean` nothing is done in the quotient `V/x`: the points of `Q = V/x` are the lines
of `V` through `P`, the `(m-1)`-space `π` of `Q` is `A`, and the hyperplanes of `Q` are the
hyperplanes of `V` through `P`.  The note's `δ` is `l5_delta` of `Lemma5Aux.lean`.

Stage 1 (`e ≥ q - 1`) is the note's.  In stage 2 (`e = q - 1` is impossible) the note adds `δ(K)`
over all hyperplanes `K` of `Q` and solves for `a = δ(π)`; here `δ(K)` is added only over the
hyperplanes that do not contain `π`, where `δ(K) = θ_(m-3) - 1` is known, and every point of `Q`
lies in at least `θ_(3m-4) - θ_(2m-2)` of them.  This gives the same contradiction without the
count of the hyperplanes through `π` and a point outside `π`.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Lemma4
import CqCover.Lemma5Aux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- Lemma 5. -/
theorem exc_ge_of_mspace (c : Config K V ι m) (A : Submodule K V) (hA : finrank K A = m)
    (hmany : Fintype.card K ^ m ≤ Nat.card {i : ι // A ≤ c.B i}) (P : Submodule K V)
    (hP : finrank K P = 1) (hPA : P ≤ A) : (Fintype.card K : ℤ) ≤ exc c P := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hdimV : finrank K V = 8 + 3 * r := by
    have := c.dimV
    omega
  -- `δ ≥ 0` on the lines through `P`
  have hδ : ∀ L ∈ linesIn P ⊤, 0 ≤ l5_delta c A L := fun L hL =>
    l5_delta_nonneg c A hmany L (mem_linesIn.mp hL).1
  -- the total of `δ`
  have htot : ∑ L ∈ linesIn P ⊤, l5_delta c A L =
      (Fintype.card K : ℤ) ^ (3 + r) * (theta (Fintype.card K) (1 + r) : ℤ) +
        exc c P * (theta (Fintype.card K) (4 + 2 * r) : ℤ) -
        ((Fintype.card K : ℤ) ^ (3 + r) - 1) * (theta (Fintype.card K) (2 + r) : ℤ) := by
    rw [l5_sum_delta c A hP le_top hPA, slice_total c P hP, top_inf_eq, hA,
      show 3 + r - 2 = 1 + r by omega, show 2 * (3 + r) - 2 = 4 + 2 * r by omega,
      show 3 + r - 1 = 2 + r by omega]
  -- stage 1: `e ≥ q - 1`
  have h1 : (Fintype.card K : ℤ) - 1 ≤ exc c P :=
    l5_stage1 _ r _ (htot ▸ Finset.sum_nonneg hδ)
  rcases h1.lt_or_eq with h | h
  · omega
  -- stage 2: `e = q - 1` is impossible
  exfalso
  have htot' : ∑ L ∈ linesIn P ⊤, l5_delta c A L =
      (theta (Fintype.card K) (2 + r) : ℤ) - 1 := by
    rw [htot, ← h]
    exact l5_tot _ r
  -- a hyperplane through `P` not containing `A` has `δ(H) ≤ θ_(m-3) - 1`
  have hH : ∀ H ∈ l5_hyps P A, ∑ L ∈ linesIn P H, l5_delta c A L ≤
      (theta (Fintype.card K) (1 + r) : ℤ) - 1 := by
    intro H hHmem
    obtain ⟨hH1, hPH, hAH⟩ := l5_mem_hyps.mp hHmem
    have hdim : finrank K (H ⊓ A : Submodule K V) = 2 + r := by
      have h3 := finrank_inf_of_not_le hH1 hAH
      rw [inf_comm]
      omega
    have hs : ∑ L ∈ linesIn P H, l5_delta c A L =
        (theta (Fintype.card K) (1 + r) : ℤ) - 1 +
          (Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H} : ℤ) *
            (Fintype.card K : ℤ) ^ (3 + 2 * r) := by
      rw [l5_sum_delta c A hP hPH hPA, slice_hyperplane c P hP H hH1 hPH, hdim, ← h,
        show 3 + r - 3 = r by omega, show 2 * (3 + r) - 3 = 3 + 2 * r by omega,
        show 2 + r - 1 = 1 + r by omega]
      exact l5_hyp _ r _
    have hsub : linesIn P H ⊆ linesIn P ⊤ := fun L hL => by
      obtain ⟨h2, hPL, -⟩ := mem_linesIn.mp hL
      exact mem_linesIn.mpr ⟨h2, hPL, le_top⟩
    have hle : ∑ L ∈ linesIn P H, l5_delta c A L ≤ ∑ L ∈ linesIn P ⊤, l5_delta c A L :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun L hL _ => hδ L hL
    rw [hs, htot'] at hle
    rw [hs]
    exact l5_tau_zero _ r hq2 _ hle
  -- double count over the hyperplanes through `P` not containing `A`
  have hdc := l5_double_count P (l5_hyps P A) (l5_delta c A)
  have hupper : ∑ H ∈ l5_hyps P A, ∑ L ∈ linesIn P H, l5_delta c A L ≤
      ((l5_hyps P A).card : ℤ) * ((theta (Fintype.card K) (1 + r) : ℤ) - 1) := by
    refine (Finset.sum_le_sum hH).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hlower : ((theta (Fintype.card K) (6 + 3 * r) : ℤ) -
      (theta (Fintype.card K) (5 + 2 * r) : ℤ)) * ((theta (Fintype.card K) (2 + r) : ℤ) - 1) ≤
      ∑ L ∈ linesIn P ⊤, (((l5_hyps P A).filter (fun H => L ≤ H)).card : ℤ) * l5_delta c A L := by
    rw [← htot', Finset.mul_sum]
    refine Finset.sum_le_sum fun L hL => mul_le_mul_of_nonneg_right ?_ (hδ L hL)
    obtain ⟨h2, hPL, -⟩ := mem_linesIn.mp hL
    have hw := l5_card_hyps_line (A := A) hPL
    rw [hdimV, hA, h2, show 8 + 3 * r - 2 = 6 + 3 * r by omega,
      show 8 + 3 * r - (3 + r) = 5 + 2 * r by omega] at hw
    have hw' : (theta (Fintype.card K) (6 + 3 * r) : ℤ) ≤
        (((l5_hyps P A).filter (fun H => L ≤ H)).card : ℤ) +
          (theta (Fintype.card K) (5 + 2 * r) : ℤ) := by
      exact_mod_cast hw
    linarith
  have hcard : ((l5_hyps P A).card : ℤ) =
      (theta (Fintype.card K) (7 + 3 * r) : ℤ) - (theta (Fintype.card K) (5 + 2 * r) : ℤ) := by
    have hc := l5_card_hyps hPA
    rw [hdimV, hA, hP, show 8 + 3 * r - 1 = 7 + 3 * r by omega,
      show 8 + 3 * r - (3 + r) = 5 + 2 * r by omega] at hc
    have hc' : ((l5_hyps P A).card : ℤ) + (theta (Fintype.card K) (5 + 2 * r) : ℤ) =
        (theta (Fintype.card K) (7 + 3 * r) : ℤ) := by
      exact_mod_cast hc
    linarith
  refine l5_final (Fintype.card K) r hq2 ?_
  rw [← hcard]
  linarith

end CqCover

#print axioms CqCover.exc_ge_of_mspace
