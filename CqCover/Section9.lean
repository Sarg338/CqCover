/-
§9 of `Cq_family_general_m.md` (Conclusion): the final count.

Every light point lies in a full subspace; the full subspaces are pairwise disjoint; each carries
excess at least q^(m-1) - q and so at most θ_(m-2) - 1 light points.  Hence there are at most
E/(q-1) light points, while at least θ_(3m-2) - E points are light: (q-1) θ_(3m-2) ≤ q E, which is
false.

Lemma 7 (m_B ≥ 1 for every block) is the explicit hypothesis `h7`, so that this file does not
depend on the file of Lemma 7; `Conclusion.lean` supplies it.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Excess
import CqCover.Lemma3b
import CqCover.Lemma8

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- The final inequality of §9 is false: `(q-1) θ_(3m-2) ≤ q E` with `E = q^2 θ_(2m-2) - 1`
cannot hold for `q ≥ 2`, `m ≥ 3`. -/
theorem s9_arith (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (hm : 3 ≤ m)
    (h : ((q : ℤ) - 1) * (theta q (3 * m - 1) : ℤ) ≤
      (q : ℤ) * ((q : ℤ) ^ 2 * (theta q (2 * m - 1) : ℤ) - 1)) : False := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := theta_mul_pred q (3 * (3 + r) - 1)
  have h2 := theta_mul_pred q (2 * (3 + r) - 1)
  rw [show 3 * (3 + r) - 1 = 5 + 2 * r + (3 + r) by omega] at h1 h
  rw [show 2 * (3 + r) - 1 = 5 + 2 * r by omega] at h2 h
  zify at h1 h2
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  rw [pow_add] at h1
  have hB : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ (3 + r) := pow_le_pow_right₀ (by linarith) (by omega)
  have hA : 0 < (q : ℤ) ^ (5 + 2 * r) := pow_pos (by linarith) _
  generalize (q : ℤ) ^ (5 + 2 * r) = A at h1 h2 hA
  generalize (q : ℤ) ^ (3 + r) = B at h1 hB
  generalize (theta q (5 + 2 * r + (3 + r)) : ℤ) = T1 at h1 h
  generalize (theta q (5 + 2 * r) : ℤ) = T2 at h2 h
  -- (q-1) T1 = A B - 1, (q-1) T2 = A - 1
  have e1 : ((q : ℤ) - 1) * T1 = A * B - 1 := by linear_combination h1
  have e2 : ((q : ℤ) - 1) * T2 = A - 1 := by linear_combination h2
  rw [e1] at h
  have h3 := mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (q : ℤ) - 1 by linarith)
  have h4 : ((q : ℤ) - 1) * ((q : ℤ) * ((q : ℤ) ^ 2 * T2 - 1)) =
      (q : ℤ) ^ 3 * (A - 1) - (q : ℤ) * ((q : ℤ) - 1) := by
    rw [← e2]
    ring
  rw [h4] at h3
  have hq3 : (8 : ℤ) ≤ (q : ℤ) ^ 3 := by nlinarith [sq_nonneg (q : ℤ)]
  have h5 : A * (q : ℤ) ^ 3 ≤ A * B := mul_le_mul_of_nonneg_left hB hA.le
  have h6 : (1 : ℤ) ≤ A * B := by nlinarith
  have h7 : A * B - 1 ≤ ((q : ℤ) - 1) * (A * B - 1) := by nlinarith
  nlinarith

open Classical in
/-- A full subspace `Z` has at most `θ_(m-2) - 1` light points, and `(q-1)(θ_(m-2) - 1) =
q^(m-1) - q ≤ e(Z)`: so `(q-1)·(number of light points of Z) ≤ e(Z)`.  `h7` is Lemma 7. -/
theorem s9_light_in_full (c : Config K V ι m) (h7 : ∀ i : ι, 1 ≤ mOf c (c.B i))
    {Z : Submodule K V} (hZ : IsFull c Z) :
    ((Fintype.card K : ℤ) - 1) *
      ((((points K V).filter (fun P => exc c P = 0)).filter (fun P => P ≤ Z)).card : ℤ) ≤
      excOn c Z := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqZ : (2 : ℤ) ≤ (Fintype.card K : ℤ) := by exact_mod_cast hq
  have hex := full_excess c h7 hZ
  have hm := c.hm
  obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 2 := ⟨m - 3, by omega⟩
  rw [hk] at hex
  -- `e(Z) > 0`
  have hpos : 0 < excOn c Z := by
    have h2 : (Fintype.card K : ℤ) ^ 2 ≤ (Fintype.card K : ℤ) ^ (k + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  -- so `Z` has a heavy point
  obtain ⟨P0, hP0, hP0ne⟩ : ∃ P ∈ (points K V).filter (fun P => P ≤ Z), exc c P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : excOn c Z = 0 := Finset.sum_eq_zero hcon
    omega
  have hsub : ((points K V).filter (fun P => exc c P = 0)).filter (fun P => P ≤ Z) ⊆
      ((points K V).filter (fun P => P ≤ Z)).erase P0 := by
    intro P hP
    rw [Finset.mem_filter, Finset.mem_filter] at hP
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun h => hP0ne (h ▸ hP.1.2), hP.1.1, hP.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hP0, card_points_filter_le, hZ.1, hk] at hcard
  have hthpos : 0 < theta (Fintype.card K) (k + 2) := theta_pos (by omega)
  have hcard' : ((((points K V).filter (fun P => exc c P = 0)).filter
      (fun P => P ≤ Z)).card : ℤ) ≤ (theta (Fintype.card K) (k + 2) : ℤ) - 1 := by
    have h : (((points K V).filter (fun P => exc c P = 0)).filter (fun P => P ≤ Z)).card + 1 ≤
        theta (Fintype.card K) (k + 2) := by omega
    have h' : ((((points K V).filter (fun P => exc c P = 0)).filter
        (fun P => P ≤ Z)).card : ℤ) + 1 ≤ (theta (Fintype.card K) (k + 2) : ℤ) := by
      exact_mod_cast h
    linarith
  have hth := theta_mul_pred (Fintype.card K) (k + 2)
  zify at hth
  have hmul := mul_le_mul_of_nonneg_left hcard'
    (show (0 : ℤ) ≤ (Fintype.card K : ℤ) - 1 by linarith)
  linarith

/-- §9: the setting of Part 1 is contradictory, given (H_m) and Lemma 7. -/
theorem config_false_of_pos (c : Config K V ι m) (hH : HypothesisH K m)
    (h7 : ∀ i : ι, 1 ≤ mOf c (c.B i)) : False := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqZ : (2 : ℤ) ≤ (Fintype.card K : ℤ) := by exact_mod_cast hq
  refine s9_arith (Fintype.card K) hq m c.hm ?_
  rw [← excOn_top c]
  -- `E` is the sum of the excess over all points
  have hE : excOn c ⊤ = ∑ P ∈ points K V, exc c P := by
    unfold excOn
    congr 1
    exact Finset.filter_true_of_mem fun _ _ => le_top
  have hnn : ∀ P ∈ points K V, 0 ≤ exc c P := fun P hP => exc_nonneg c P (mem_points.mp hP)
  -- light and heavy points
  have hsplit : ((points K V).filter (fun P => exc c P = 0)).card +
      ((points K V).filter (fun P => ¬ exc c P = 0)).card =
      theta (Fintype.card K) (3 * m - 1) := by
    rw [Finset.card_filter_add_card_filter_not, card_points_univ, c.dimV]
  -- the heavy points number at most `E`
  have hheavy : (((points K V).filter (fun P => ¬ exc c P = 0)).card : ℤ) ≤ excOn c ⊤ := by
    rw [hE]
    calc (((points K V).filter (fun P => ¬ exc c P = 0)).card : ℤ)
        = ∑ _P ∈ (points K V).filter (fun P => ¬ exc c P = 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ (points K V).filter (fun P => ¬ exc c P = 0), exc c P :=
          Finset.sum_le_sum fun P hP => by
            rw [Finset.mem_filter] at hP
            have := hnn P hP.1
            omega
      _ ≤ ∑ P ∈ points K V, exc c P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun P hP _ => hnn P hP
  -- every light point lies in a full subspace
  have hcov : (points K V).filter (fun P => exc c P = 0) ⊆
      (Finset.univ.filter (fun Z : Submodule K V => IsFull c Z)).biUnion
        (fun Z => ((points K V).filter (fun P => exc c P = 0)).filter (fun P => P ≤ Z)) := by
    intro P hP
    have hP' := Finset.mem_filter.mp hP
    obtain ⟨Z, hZ, hPZ⟩ := exists_full c P (mem_points.mp hP'.1) hP'.2
    rw [Finset.mem_biUnion]
    exact ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩, Finset.mem_filter.mpr ⟨hP, hPZ⟩⟩
  have hc1 : ((points K V).filter (fun P => exc c P = 0)).card ≤
      ∑ Z ∈ Finset.univ.filter (fun Z : Submodule K V => IsFull c Z),
        (((points K V).filter (fun P => exc c P = 0)).filter (fun P => P ≤ Z)).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hc1' : (((points K V).filter (fun P => exc c P = 0)).card : ℤ) ≤
      ∑ Z ∈ Finset.univ.filter (fun Z : Submodule K V => IsFull c Z),
        ((((points K V).filter (fun P => exc c P = 0)).filter (fun P => P ≤ Z)).card : ℤ) := by
    exact_mod_cast hc1
  -- each full subspace pays for its light points
  have hc2 : ((Fintype.card K : ℤ) - 1) *
      (((points K V).filter (fun P => exc c P = 0)).card : ℤ) ≤
      ∑ Z ∈ Finset.univ.filter (fun Z : Submodule K V => IsFull c Z), excOn c Z := by
    refine (mul_le_mul_of_nonneg_left hc1' (by linarith)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Z hZ => s9_light_in_full c h7 (Finset.mem_filter.mp hZ).2
  -- the full subspaces are pairwise disjoint, so their excesses add up to at most `E`
  have hc3 : ∑ Z ∈ Finset.univ.filter (fun Z : Submodule K V => IsFull c Z), excOn c Z ≤
      excOn c ⊤ := by
    rw [hE]
    unfold excOn
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P hP _ => hnn P hP
      intro P hP
      obtain ⟨Z, _, hP⟩ := Finset.mem_biUnion.mp hP
      exact (Finset.mem_filter.mp hP).1
    · intro Z hZ Z' hZ' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P hP hP'
      rw [Finset.mem_filter] at hP hP'
      exact full_disjoint c hH (Finset.mem_filter.mp hZ).2 (Finset.mem_filter.mp hZ').2 hne P
        (mem_points.mp hP.1) hP.2 hP'.2
  have hs : (((points K V).filter (fun P => exc c P = 0)).card : ℤ) +
      (((points K V).filter (fun P => ¬ exc c P = 0)).card : ℤ) =
      (theta (Fintype.card K) (3 * m - 1) : ℤ) := by
    exact_mod_cast hsplit
  rw [← hs]
  have hmul := mul_le_mul_of_nonneg_left hheavy
    (show (0 : ℤ) ≤ (Fintype.card K : ℤ) - 1 by linarith)
  linarith [hc2.trans hc3]

end CqCover

#print axioms CqCover.config_false_of_pos
