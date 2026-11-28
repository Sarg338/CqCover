/-
Tools for Lemma 7 of `Cq_family_general_m.md` (§7).

The blocks are an indexed family, so the note's "partners of index i" are replaced by a number
attached to EVERY index `j`: `l7_w c i j`, the number of hyperplanes containing `B i ⊔ B j`
(the note's weight θ_i; it is 0 when the two blocks span `V`, and `theta q m` when `B j = B i`).
No distinctness of blocks is used anywhere.

For a block `B = B i` with `m_B = 0` the whole counting part of §7 is ONE identity
(`l7_identity`):

  Σ_{y outside B} (e(y) + q T_y - q)  =  - q^m Σ_{j ≠ i} w_j (w_j - 1),

where `T_y = pairCount c (B ⊔ y) y` is the number `T` of Lemma 6.  Every term on the left is
`≥ 0` (Lemma 6 and Lemma 1), every term on the right is `≤ 0`.  Hence both sides vanish
(`l7_equality`): `w_j ≤ 1` for every `j ≠ i` (the note's Ω = 0; in particular no other index
carries the subspace `B`), and `e(y) + q T_y = q` at every point outside `B` (so a point of
positive excess outside `B` has `T_y = 0`).  `l7_final` is the closing argument of §7.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Excess
import CqCover.Lemma2
import CqCover.Lemma3
import CqCover.Lemma3b
import CqCover.Lemma5
import CqCover.Lemma6

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

open Classical in
/-- The points outside the subspace `W`. -/
noncomputable def l7_out (W : Submodule K V) : Finset (Submodule K V) :=
  (points K V).filter (fun P => ¬ P ≤ W)

/-- The weight of the index `j` with respect to the block `B i`: the number
`theta q (dim V - dim (B i ⊔ B j))` of hyperplanes containing both `B i` and `B j`. -/
noncomputable def l7_w (c : Config K V ι m) (i j : ι) : ℕ :=
  theta (Fintype.card K) (finrank K V - finrank K (c.B i ⊔ c.B j : Submodule K V))

theorem l7_mem_out {W P : Submodule K V} : P ∈ l7_out W ↔ finrank K P = 1 ∧ ¬ P ≤ W := by
  simp [l7_out, mem_points]

omit [Fintype K] [Module.Finite K V] in
/-- A subspace all of whose points lie in `A` lies in `A`. -/
theorem l7_le_of_points {W A : Submodule K V}
    (h : ∀ P : Submodule K V, finrank K P = 1 → P ≤ W → P ≤ A) : W ≤ A := by
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0]
    exact A.zero_mem
  · exact h (K ∙ v) (finrank_span_singleton hv0)
      ((Submodule.span_singleton_le_iff_mem v W).mpr hv) (Submodule.mem_span_singleton_self v)

/-- `B ⊔ y` is a `2m`-space for a point `y` outside the block `B`. -/
theorem l7_finrank_sup_point (c : Config K V ι m) (i : ι) {P : Submodule K V}
    (hP : finrank K P = 1) (hPB : ¬ P ≤ c.B i) :
    finrank K (c.B i ⊔ P : Submodule K V) = 2 * m := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) P
  have h2 : finrank K (c.B i ⊓ P : Submodule K V) < finrank K P :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_right (fun e => hPB (inf_eq_right.mp e)))
  rw [c.dimB, hP] at h1
  have := c.hm
  omega

/-! ### The number `T` of Lemma 6 as a sum over the indices -/

open Classical in
/-- `T = Σ_j [P ≤ B j] · (number of hyperplanes containing G ⊔ B j)`. -/
theorem l7_pairCount_eq (c : Config K V ι m) (G P : Submodule K V) :
    pairCount c G P = ∑ j : ι, if P ≤ c.B j then
      theta (Fintype.card K) (finrank K V - finrank K (G ⊔ c.B j : Submodule K V)) else 0 := by
  rw [pairCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← Finset.univ_product_univ, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← card_hyperplanes_ge, Finset.card_filter, hyperplanes, Finset.sum_filter]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [h, true_and, sup_le_iff]
    split_ifs <;> simp_all
  · refine Finset.sum_eq_zero fun H _ => ?_
    simp [h]

open Classical in
/-- For `G = B i ⊔ P`: `T = Σ_j [P ≤ B j] · w_j`. -/
theorem l7_pairCount_sup (c : Config K V ι m) (i : ι) (P : Submodule K V) :
    pairCount c (c.B i ⊔ P) P = ∑ j : ι, if P ≤ c.B j then l7_w c i j else 0 := by
  rw [l7_pairCount_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [l7_w, sup_assoc, sup_eq_right.mpr h]
  · rfl

/-! ### Counts -/

open Classical in
/-- The points of `B j` outside `B i`: `q^(m-1) (θ_(m-1) - w_j)` of them. -/
theorem l7_card_out_filter (c : Config K V ι m) (i j : ι) :
    (((l7_out (c.B i)).filter (fun P => P ≤ c.B j)).card : ℤ) =
      (Fintype.card K : ℤ) ^ (m - 1) *
        ((theta (Fintype.card K) m : ℤ) - (l7_w c i j : ℤ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  set q := Fintype.card K with hq
  have hsplit : ((l7_out (c.B i)).filter (fun P => P ≤ c.B j)).card +
      theta q (finrank K (c.B i ⊓ c.B j : Submodule K V)) = theta q (finrank K (c.B j)) := by
    have e1 : (l7_out (c.B i)).filter (fun P => P ≤ c.B j) =
        ((points K V).filter (fun P => P ≤ c.B j)).filter (fun P => ¬ P ≤ c.B i) := by
      unfold l7_out
      rw [Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr fun P _ => and_comm
    have e2 : (points K V).filter (fun P => P ≤ c.B i ⊓ c.B j) =
        ((points K V).filter (fun P => P ≤ c.B j)).filter (fun P => P ≤ c.B i) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun P _ => by rw [le_inf_iff, and_comm]
    rw [e1, ← card_points_le (c.B j), ← card_points_le (c.B i ⊓ c.B j), e2, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) (c.B j)
  have h2 := (c.B i ⊔ c.B j).finrank_le
  have h5 : finrank K (c.B i ⊓ c.B j : Submodule K V) ≤ finrank K (c.B i) :=
    Submodule.finrank_mono inf_le_left
  rw [c.dimB] at h5
  rw [c.dimB, c.dimB] at h1
  rw [c.dimV] at h2
  rw [c.dimB] at hsplit
  unfold l7_w
  rw [c.dimV]
  obtain ⟨a, ha⟩ : ∃ a, 3 * (3 + r) - 1 - finrank K (c.B i ⊔ c.B j : Submodule K V) = a :=
    ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a + a' = 3 + r := ⟨3 + r - a, by omega⟩
  have hd : finrank K (c.B i ⊓ c.B j : Submodule K V) = 2 + r + a := by omega
  rw [ha, ← hq]
  rw [hd, show 2 * (3 + r) - 1 = 2 + r + a + a' by omega] at hsplit
  have h3 := theta_add q (2 + r + a) a'
  have h4 := theta_add q a a'
  rw [ha'] at h4
  rw [show 3 + r - 1 = 2 + r by omega]
  zify at hsplit h3 h4
  linear_combination hsplit + h3 - (q : ℤ) ^ (2 + r) * h4

open Classical in
/-- The number of points outside a subspace. -/
theorem l7_card_out (W : Submodule K V) :
    ((l7_out W).card : ℤ) = (theta (Fintype.card K) (finrank K V) : ℤ) -
      (theta (Fintype.card K) (finrank K W) : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := points K V) (fun P => P ≤ W)
  rw [card_points_le, card_points_univ] at h
  rw [l7_out]
  zify at h
  linarith

open Classical in
/-- The excess outside a subspace. -/
theorem l7_sum_exc_out (c : Config K V ι m) (W : Submodule K V) :
    ∑ P ∈ l7_out W, exc c P = excOn c ⊤ - excOn c W := by
  have h := Finset.sum_filter_add_sum_filter_not (points K V) (fun P => P ≤ W) (exc c)
  have htop : excOn c ⊤ = ∑ P ∈ points K V, exc c P := by
    rw [excOn]
    congr 1
    exact Finset.filter_true_of_mem fun P _ => le_top
  rw [htop, excOn, l7_out, ← h]
  ring

/-- `Σ_j w_j = m_B + q θ_(m-1)`. -/
theorem l7_sum_w (c : Config K V ι m) (i : ι) :
    ∑ j : ι, (l7_w c i j : ℤ) =
      mOf c (c.B i) + (Fintype.card K : ℤ) * (theta (Fintype.card K) m : ℤ) := by
  have h : 3 * m - 1 - (2 * m - 1) = m := by have := c.hm; omega
  rw [mOf_eq]
  unfold l7_w
  rw [c.dimB, c.dimV, h]
  ring

omit [Module.Finite K V] in
/-- The index `i` itself has weight `θ_(m-1)`. -/
theorem l7_w_self (c : Config K V ι m) (i : ι) : l7_w c i i = theta (Fintype.card K) m := by
  have h : 3 * m - 1 - (2 * m - 1) = m := by have := c.hm; omega
  rw [l7_w, sup_idem, c.dimB, c.dimV, h]

/-- An index of weight 1 meets `B i` in an `m`-space. -/
theorem l7_finrank_inf_of_w (c : Config K V ι m) (i j : ι) (hw : l7_w c i j = 1) :
    finrank K (c.B i ⊓ c.B j : Submodule K V) = m := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) (c.B j)
  have h2 := (c.B i ⊔ c.B j).finrank_le
  rw [c.dimB, c.dimB] at h1
  rw [c.dimV] at h2
  have hm := c.hm
  have hq : 0 < Fintype.card K := Fintype.card_pos
  unfold l7_w at hw
  rw [c.dimV] at hw
  obtain ⟨a, ha⟩ : ∃ a, 3 * m - 1 - finrank K (c.B i ⊔ c.B j : Submodule K V) = a := ⟨_, rfl⟩
  rw [ha] at hw
  have ha1 : a = 1 := by
    rcases Nat.lt_trichotomy a 1 with h | h | h
    · have h0 : a = 0 := by omega
      rw [h0, theta_zero] at hw
      omega
    · exact h
    · have h3 := theta_mono (Fintype.card K) (show 2 ≤ a by omega)
      rw [theta_two] at h3
      omega
  omega

/-! ### The sum of `T_y` over the points outside `B` -/

open Classical in
/-- `Σ_{y outside B} T_y = q^(m-1) Σ_j w_j (θ_(m-1) - w_j)`: the count of the triples
(hyperplane `H ⊇ B`, index `j` with `B j ≤ H`, point `y` of `B j` outside `B`). -/
theorem l7_sum_pairCount (c : Config K V ι m) (i : ι) :
    ∑ P ∈ l7_out (c.B i), (pairCount c (c.B i ⊔ P) P : ℤ) =
      (Fintype.card K : ℤ) ^ (m - 1) *
        ∑ j : ι, (l7_w c i j : ℤ) * ((theta (Fintype.card K) m : ℤ) - (l7_w c i j : ℤ)) := by
  simp only [l7_pairCount_sup]
  push_cast
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, l7_card_out_filter]
  ring

/-! ### The identity and its equality case -/

open Classical in
/-- The counting part of §7 as one identity, for a block with `m_B = 0`. -/
theorem l7_identity (c : Config K V ι m) (i : ι) (hm0 : mOf c (c.B i) = 0) :
    ∑ P ∈ l7_out (c.B i), (exc c P +
        (Fintype.card K : ℤ) * (pairCount c (c.B i ⊔ P) P : ℤ) - (Fintype.card K : ℤ)) =
      -((Fintype.card K : ℤ) ^ m *
        ∑ j ∈ Finset.univ.erase i, (l7_w c i j : ℤ) * ((l7_w c i j : ℤ) - 1)) := by
  have hS1 := l7_sum_w c i
  rw [hm0, zero_add] at hS1
  have hE := excOn_top c
  have hB := excOn_block c i
  rw [hm0, mul_zero, add_zero] at hB
  have hT := l7_sum_pairCount c i
  have hC := l7_card_out (K := K) (c.B i)
  have hX := l7_sum_exc_out c (c.B i)
  have hErase : ∑ j ∈ Finset.univ.erase i, (l7_w c i j : ℤ) * ((l7_w c i j : ℤ) - 1) =
      ∑ j : ι, (l7_w c i j : ℤ) * ((l7_w c i j : ℤ) - 1) -
        (theta (Fintype.card K) m : ℤ) * ((theta (Fintype.card K) m : ℤ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), l7_w_self]
    ring
  have e1 : ∑ j : ι, (l7_w c i j : ℤ) * ((theta (Fintype.card K) m : ℤ) - (l7_w c i j : ℤ)) =
      (theta (Fintype.card K) m : ℤ) * ∑ j : ι, (l7_w c i j : ℤ) -
        ∑ j : ι, (l7_w c i j : ℤ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ j : ι, (l7_w c i j : ℤ) * ((l7_w c i j : ℤ) - 1) =
      ∑ j : ι, (l7_w c i j : ℤ) ^ 2 - ∑ j : ι, (l7_w c i j : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, hT, hX, hE, hB, hC, hErase, e1, e2, hS1, c.dimB, c.dimV]
  generalize (∑ j : ι, (l7_w c i j : ℤ) ^ 2) = Q2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  set q := Fintype.card K with hq
  have h1 := theta_add q (2 + r) (3 + r)
  have h2 := theta_add q (5 + 2 * r) (3 + r)
  have h3 := theta_mul_pred q (3 + r)
  rw [show 2 + r + (3 + r) = 5 + 2 * r by omega] at h1
  rw [show 5 + 2 * r + (3 + r) = 8 + 3 * r by omega] at h2
  rw [show 2 * (3 + r) - 1 = 5 + 2 * r by omega, show 3 * (3 + r) - 1 = 8 + 3 * r by omega,
    show 3 + r - 1 = 2 + r by omega]
  zify at h1 h2 h3
  linear_combination (q : ℤ) ^ 2 * h1 - (q : ℤ) * h2 +
    (q : ℤ) ^ (3 + r) * (theta q (3 + r) : ℤ) * h3

/-- Every term of the left side of `l7_identity` is non-negative (Lemma 6 and Lemma 1). -/
theorem l7_term_nonneg (c : Config K V ι m) (i : ι) {P : Submodule K V}
    (hP : P ∈ l7_out (c.B i)) :
    0 ≤ exc c P + (Fintype.card K : ℤ) * (pairCount c (c.B i ⊔ P) P : ℤ) -
      (Fintype.card K : ℤ) := by
  obtain ⟨hP1, hPB⟩ := l7_mem_out.mp hP
  have hq : (0 : ℤ) ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (pairCount c (c.B i ⊔ P) P) with h0 | hpos
  · have h := exc_ge_of_pairCount_zero c _ (l7_finrank_sup_point c i hP1 hPB) P hP1
      le_sup_right h0
    rw [h0]
    push_cast
    linarith
  · have h1 := exc_nonneg c P hP1
    have h2 : (1 : ℤ) ≤ (pairCount c (c.B i ⊔ P) P : ℤ) := by exact_mod_cast hpos
    nlinarith [mul_nonneg hq (sub_nonneg.mpr h2)]

open Classical in
/-- The equality case: if `m_B = 0` then every other index has weight at most 1, and
`e(y) + q T_y = q` at every point `y` outside `B`. -/
theorem l7_equality (c : Config K V ι m) (i : ι) (hm0 : mOf c (c.B i) = 0) :
    (∀ j, j ≠ i → l7_w c i j ≤ 1) ∧
      ∀ P ∈ l7_out (c.B i), exc c P +
        (Fintype.card K : ℤ) * (pairCount c (c.B i ⊔ P) P : ℤ) - (Fintype.card K : ℤ) = 0 := by
  have hid := l7_identity c i hm0
  have hL := Finset.sum_nonneg (fun P (hP : P ∈ l7_out (c.B i)) => l7_term_nonneg c i hP)
  have hterm : ∀ j ∈ Finset.univ.erase i,
      0 ≤ (l7_w c i j : ℤ) * ((l7_w c i j : ℤ) - 1) := by
    intro j _
    rcases Nat.eq_zero_or_pos (l7_w c i j) with h | h
    · rw [h]
      simp
    · have h' : (1 : ℤ) ≤ (l7_w c i j : ℤ) := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have hR := Finset.sum_nonneg hterm
  have hqm : (0 : ℤ) < (Fintype.card K : ℤ) ^ m :=
    pow_pos (by exact_mod_cast Fintype.card_pos) m
  have hR0 : ∑ j ∈ Finset.univ.erase i, (l7_w c i j : ℤ) * ((l7_w c i j : ℤ) - 1) = 0 := by
    rw [hid] at hL
    nlinarith [mul_nonneg hqm.le hR]
  refine ⟨fun j hj => ?_, ?_⟩
  · have h := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hR0 j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    by_contra hcon
    have h' : (2 : ℤ) ≤ (l7_w c i j : ℤ) := by exact_mod_cast (show 2 ≤ l7_w c i j by omega)
    nlinarith
  · rw [hR0, mul_zero, neg_zero] at hid
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun P (hP : P ∈ l7_out (c.B i)) => l7_term_nonneg c i hP)).mp hid

open Classical in
/-- If `m_B = 0` and every other index has weight at most 1, exactly `q^m - 1` other indices
have weight 1. -/
theorem l7_card_partners (c : Config K V ι m) (i : ι) (hm0 : mOf c (c.B i) = 0)
    (hw : ∀ j, j ≠ i → l7_w c i j ≤ 1) :
    ((Finset.univ.erase i).filter (fun j => l7_w c i j = 1)).card + 1 = Fintype.card K ^ m := by
  have h1 : ∑ j ∈ Finset.univ.erase i, l7_w c i j =
      ((Finset.univ.erase i).filter (fun j => l7_w c i j = 1)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := hw j (Finset.mem_erase.mp hj).1
    split_ifs with h <;> omega
  have h2 := l7_sum_w c i
  rw [hm0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), l7_w_self] at h2
  have h3 := theta_mul_pred (Fintype.card K) m
  rw [← h1]
  zify at h3 ⊢
  linarith

open Classical in
/-- A point of positive excess on an index of weight 1 lies in `B` (in the equality case). -/
theorem l7_heavy_le (c : Config K V ι m) (i j : ι) (hw : l7_w c i j = 1)
    (hzero : ∀ P ∈ l7_out (c.B i), exc c P +
      (Fintype.card K : ℤ) * (pairCount c (c.B i ⊔ P) P : ℤ) - (Fintype.card K : ℤ) = 0)
    {P : Submodule K V} (hP : finrank K P = 1) (hPj : P ≤ c.B j) (hheavy : 0 < exc c P) :
    P ≤ c.B i := by
  by_contra hPB
  have h0 := hzero P (l7_mem_out.mpr ⟨hP, hPB⟩)
  have hT : 1 ≤ pairCount c (c.B i ⊔ P) P := by
    rw [l7_pairCount_sup]
    calc 1 = if P ≤ c.B j then l7_w c i j else 0 := by simp [hPj, hw]
      _ ≤ _ := Finset.single_le_sum
        (f := fun j => if P ≤ c.B j then l7_w c i j else 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
  have hT' : (1 : ℤ) ≤ (pairCount c (c.B i ⊔ P) P : ℤ) := by exact_mod_cast hT
  have hq : (0 : ℤ) ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hT')]

/-! ### The closing argument of §7 -/

/-- Lemma 7 in contrapositive form: no block has `m_B = 0`. -/
theorem l7_final (c : Config K V ι m) (hH : HypothesisH K m) (i : ι)
    (hm0 : mOf c (c.B i) = 0) : False := by
  classical
  obtain ⟨hw, hzero⟩ := l7_equality c i hm0
  have hcard := l7_card_partners c i hm0 hw
  have hm := c.hm
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqm : 2 ≤ Fintype.card K ^ m := by
    have h := Nat.pow_le_pow_right (by omega : 0 < Fintype.card K) (by omega : 1 ≤ m)
    rw [pow_one] at h
    omega
  -- a partner exists
  have hpos : 0 < ((Finset.univ.erase i).filter (fun j => l7_w c i j = 1)).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hj1, hwj⟩ := Finset.mem_filter.mp hj
  have hAdim : finrank K (c.B i ⊓ c.B j : Submodule K V) = m := l7_finrank_inf_of_w c i j hwj
  -- e(B j) = e(A), A = B i ⊓ B j: the heavy points of B j lie in B i
  have hBj : excOn c (c.B i ⊓ c.B j) = excOn c (c.B j) := by
    unfold excOn
    apply Finset.sum_subset
    · intro P hP
      rw [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, hP.2.trans inf_le_right⟩
    · intro P hP hPA
      rw [Finset.mem_filter] at hP
      by_contra hne
      have hp : 0 < exc c P :=
        lt_of_le_of_ne (exc_nonneg c P (mem_points.mp hP.1)) (Ne.symm hne)
      exact hPA (Finset.mem_filter.mpr
        ⟨hP.1, le_inf (l7_heavy_le c i j hwj hzero (mem_points.mp hP.1) hP.2 hp) hP.2⟩)
  -- e(B j) ≥ e_0 = e(B i)
  have hmj : 0 ≤ mOf c (c.B j) := by
    unfold mOf
    exact Finset.sum_nonneg fun H hH' =>
      uOf_nonneg c hH H (mem_hyperplanes.mp (Finset.mem_filter.mp hH').1)
  have hej := excOn_block c j
  have hei := excOn_block c i
  rw [hm0, mul_zero, add_zero] at hei
  have hpow : (0 : ℤ) ≤ (Fintype.card K : ℤ) ^ (m - 1) := by positivity
  -- e(B i) = e(A) + (excess of the points of B i outside B j)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((points K V).filter (fun P => P ≤ c.B i)) (fun P => P ≤ c.B j) (exc c)
  have hfirst : ∑ P ∈ ((points K V).filter (fun P => P ≤ c.B i)).filter (fun P => P ≤ c.B j),
      exc c P = excOn c (c.B i ⊓ c.B j) := by
    unfold excOn
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun P _ => ?_) (fun _ _ => rfl)
    rw [le_inf_iff]
  have hrest : ∀ P ∈ ((points K V).filter (fun P => P ≤ c.B i)).filter (fun P => ¬ P ≤ c.B j),
      0 ≤ exc c P := fun P hP =>
    exc_nonneg c P (mem_points.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1)
  have hrestsum := Finset.sum_nonneg hrest
  have hi_eq : ∑ P ∈ (points K V).filter (fun P => P ≤ c.B i), exc c P = excOn c (c.B i) := rfl
  rw [hfirst, hi_eq] at hsplit
  have hrest0 : ∑ P ∈ ((points K V).filter (fun P => P ≤ c.B i)).filter
      (fun P => ¬ P ≤ c.B j), exc c P = 0 := by
    nlinarith [mul_nonneg hpow hmj]
  -- the heavy points of B i lie in B j
  have hheavyi : ∀ P : Submodule K V, finrank K P = 1 → P ≤ c.B i → 0 < exc c P →
      P ≤ c.B j := by
    intro P hP hPi hh
    by_contra hPj
    have h := (Finset.sum_eq_zero_iff_of_nonneg hrest).mp hrest0 P
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_points.mpr hP, hPi⟩, hPj⟩)
    omega
  -- every index of weight 1 contains A
  have hAle : ∀ k, k ≠ i → l7_w c i k = 1 → c.B i ⊓ c.B j ≤ c.B k := by
    intro k hki hwk
    have hdimk := l7_finrank_inf_of_w c i k hwk
    have hle : c.B i ⊓ c.B k ≤ c.B i ⊓ c.B j := by
      apply l7_le_of_points
      intro P hP hPle
      have hheavy := heavy_of_inf c i k (Ne.symm hki) hdimk.ge P hP hPle
      exact le_inf (hPle.trans inf_le_left) (hheavyi P hP (hPle.trans inf_le_left) hheavy)
    have heq : c.B i ⊓ c.B k = c.B i ⊓ c.B j :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hdimk, hAdim])
    rw [← heq]
    exact inf_le_right
  -- A lies in at least q^m blocks
  have hmany : Fintype.card K ^ m ≤ Nat.card {k : ι // c.B i ⊓ c.B j ≤ c.B k} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hcard,
      ← Finset.card_insert_of_notMem (a := i) (by simp)]
    apply Finset.card_le_card
    intro k hk
    rw [Finset.mem_insert] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    rcases hk with rfl | hk
    · exact inf_le_left
    · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      exact hAle k (Finset.mem_erase.mp hk1).1 hk2
  -- Lemma 5: every point of A has excess at least q
  have hsumA : (Fintype.card K : ℤ) * (theta (Fintype.card K) m : ℤ) ≤
      excOn c (c.B i ⊓ c.B j) := by
    unfold excOn
    calc (Fintype.card K : ℤ) * (theta (Fintype.card K) m : ℤ)
        = ∑ _P ∈ (points K V).filter (fun P => P ≤ c.B i ⊓ c.B j), (Fintype.card K : ℤ) := by
          rw [Finset.sum_const, card_points_le, hAdim, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun P hP =>
          exc_ge_of_mspace c _ hAdim hmany P (mem_points.mp (Finset.mem_filter.mp hP).1)
            (Finset.mem_filter.mp hP).2
  -- q θ_(m-1) = q + q^2 θ_(m-2) > e_0
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hth := theta_succ' (Fintype.card K) k
  rw [show k + 1 - 1 = k by omega] at hei hej
  zify at hth
  have hq0 : (0 : ℤ) ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hpow hmj]

end CqCover
