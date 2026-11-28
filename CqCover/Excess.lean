/-
§1 of `Cq_family_general_m.md` after Lemma 1: the total excess E and the remarks (1a), (1b).

  E := e(V) = b θ_(2m-2) - d_0 θ_(3m-2) = q^2 θ_(2m-2) - 1.
  (1a) If two different blocks meet in dimension ≥ m, every point of their intersection is heavy.
  (1b) If x is light, the blocks through x are exactly the blocks containing Z(x), and any two of
       them span V.
(θ_(2m-2) of the note is `theta q (2m-1)` here.)
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.ExcessAux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- The excess of a point is non-negative (Lemma 1). -/
theorem exc_nonneg (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    0 ≤ exc c P := by
  have h := deg_ge c P hP
  have h' : ((Fintype.card K ^ m + 1 : ℕ) : ℤ) ≤ (deg c.B P : ℤ) := by exact_mod_cast h
  push_cast at h'
  unfold exc
  linarith

/-- The total excess: `E = q^2 θ_(2m-2) - 1`. -/
theorem excOn_top (c : Config K V ι m) :
    excOn c ⊤ = (Fintype.card K : ℤ) ^ 2 * (theta (Fintype.card K) (2 * m - 1) : ℤ) - 1 := by
  rw [excOn_eq]
  have hB : ∀ i, finrank K (⊤ ⊓ c.B i : Submodule K V) = 2 * m - 1 := fun i => by
    rw [top_inf_eq, c.dimB]
  simp only [hB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, finrank_top, c.dimV]
  have hid := theta_excess_identity (Fintype.card K) m (by have := c.hm; omega)
  have hc := c.card
  unfold bStar at hc
  have hc' : (Fintype.card ι : ℤ) = (Fintype.card K : ℤ) ^ (2 * m) + (Fintype.card K : ℤ) ^ m +
      (Fintype.card K : ℤ) ^ 2 + (Fintype.card K : ℤ) := by
    have h : ((Fintype.card ι + 1 : ℕ) : ℤ) = ((Fintype.card K ^ (2 * m) + Fintype.card K ^ m +
        Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℤ) := by rw [hc]
    push_cast at h
    linarith
  have hid' : ((Fintype.card K : ℤ) ^ m + 1) * (theta (Fintype.card K) (3 * m - 1) : ℤ) =
      ((Fintype.card K : ℤ) ^ (2 * m) + (Fintype.card K : ℤ) ^ m + (Fintype.card K : ℤ)) *
        (theta (Fintype.card K) (2 * m - 1) : ℤ) + 1 := by
    exact_mod_cast hid
  rw [hc', hid']
  ring

/-- (1a): if two blocks with different indices meet in dimension at least `m`, every point of
their intersection has positive excess. -/
theorem heavy_of_inf (c : Config K V ι m) (i j : ι) (hij : i ≠ j)
    (hdim : m ≤ finrank K (c.B i ⊓ c.B j : Submodule K V)) (P : Submodule K V)
    (hP : finrank K P = 1) (hPle : P ≤ c.B i ⊓ c.B j) : 0 < exc c P := by
  rcases (exc_nonneg c P hP).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨Z, hZ, _, hall⟩ := light_point c P hP (deg_of_exc_eq_zero h.symm)
    have hZeq := hall i j hij (hPle.trans inf_le_left) (hPle.trans inf_le_right)
    rw [hZeq, hZ] at hdim
    have := c.hm
    omega

/-- (1b): at a point of excess 0 there is an `(m-1)`-dimensional subspace `Z` through the point
such that the blocks through the point are exactly the blocks containing `Z`, and two such blocks
with different indices meet exactly in `Z` and span `V`. -/
theorem light_blocks (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hlight : exc c P = 0) :
    ∃ Z : Submodule K V, finrank K Z = m - 1 ∧ P ≤ Z ∧ (∀ i : ι, P ≤ c.B i ↔ Z ≤ c.B i) ∧
      ∀ i j : ι, i ≠ j → Z ≤ c.B i → Z ≤ c.B j → c.B i ⊓ c.B j = Z ∧ c.B i ⊔ c.B j = ⊤ := by
  classical
  have hdeg := deg_of_exc_eq_zero hlight
  obtain ⟨Z, hZ, hPZ, hall⟩ := light_point c P hP hdeg
  refine ⟨Z, hZ, hPZ, fun i => ⟨fun hi => ?_, fun hi => hPZ.trans hi⟩, ?_⟩
  · -- another block through `P`
    have hcard : 1 < (Finset.univ.filter (fun k => P ≤ c.B k)).card := by
      rw [← deg_eq_card, hdeg]
      have : 0 < Fintype.card K ^ m := pow_pos Fintype.card_pos m
      omega
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard i
    have hPj : P ≤ c.B j := (Finset.mem_filter.mp hj).2
    rw [← hall i j (Ne.symm hji) hi hPj]
    exact inf_le_left
  · intro i j hij hi hj
    have hinf := hall i j hij (hPZ.trans hi) (hPZ.trans hj)
    refine ⟨hinf, Submodule.eq_top_of_finrank_eq ?_⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) (c.B j)
    rw [hinf, hZ, c.dimB, c.dimB] at h1
    rw [c.dimV]
    have := c.hm
    omega

end CqCover

#print axioms CqCover.exc_nonneg
#print axioms CqCover.excOn_top
#print axioms CqCover.heavy_of_inf
#print axioms CqCover.light_blocks
