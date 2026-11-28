/-
Geometry for Theorem A (Part A of `C2_8_5_2_equals_79.md`).

`D` is a finite set of subspaces of `V` (the blocks).  No quotient spaces are used:

  * `ta_up U`    : the subspaces `L ≥ U` with `dim L = dim U + 1`
                   (`U = ⊥`: the points of `V`; `U = x` a point: the lines through `x`, i.e. the
                   points of `V/x`; `U = Y` a line: the planes through `Y`);
  * `ta_thr D U` : the blocks through `U` (its cardinality is `deg` for a point, `μ` for a line);
  * `ta_pairs S k` : the ordered pairs of different members of `S` that meet in dimension `k`.

`ta_star_sum` and `ta_star_pairs` are the two double counts around a subspace `U`.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Lemma1Aux
import CqCover.Lemma2Aux
import CqCover.TheoremAAux1

open Module Finset

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V]

/-- The numbers of points of the spaces of dimension 0, ..., 7 over the field with two elements. -/
theorem ta_theta_two : theta 2 0 = 0 ∧ theta 2 1 = 1 ∧ theta 2 2 = 3 ∧ theta 2 3 = 7 ∧
    theta 2 4 = 15 ∧ theta 2 5 = 31 ∧ theta 2 6 = 63 ∧ theta 2 7 = 127 := by
  simp [theta, Finset.sum_range_succ]

/-! ### Subspaces one dimension above `U` -/

open Classical in
/-- The subspaces `L ≥ U` with `dim L = dim U + 1`. -/
noncomputable def ta_up (U : Submodule K V) : Finset (Submodule K V) :=
  Finset.univ.filter (fun L => finrank K L = finrank K U + 1 ∧ U ≤ L)

theorem ta_mem_up {U L : Submodule K V} :
    L ∈ ta_up U ↔ finrank K L = finrank K U + 1 ∧ U ≤ L := by
  simp [ta_up]

open Classical in
/-- The members of `ta_up U` inside a subspace `W ≥ U`. -/
theorem ta_card_up_le {U W : Submodule K V} (h : U ≤ W) :
    ((ta_up U).filter (fun L => L ≤ W)).card =
      theta (Fintype.card K) (finrank K W - finrank K U) := by
  rw [← card_covers_between h, Nat.card_eq_fintype_card, Fintype.card_subtype, ta_up,
    Finset.filter_filter]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- The number of members of `ta_up U`. -/
theorem ta_card_up (U : Submodule K V) :
    (ta_up U).card = theta (Fintype.card K) (finrank K V - finrank K U) := by
  classical
  have h := ta_card_up_le (le_top : U ≤ ⊤)
  rw [finrank_top] at h
  rw [← h]
  congr 1
  exact (Finset.filter_true_of_mem fun L _ => le_top).symm

theorem ta_mem_up_bot {x : Submodule K V} : x ∈ ta_up (⊥ : Submodule K V) ↔ finrank K x = 1 := by
  rw [ta_mem_up, finrank_bot]
  simp

/-! ### Blocks through a subspace -/

open Classical in
/-- The blocks through `U`. -/
noncomputable def ta_thr (D : Finset (Submodule K V)) (U : Submodule K V) :
    Finset (Submodule K V) :=
  D.filter (fun B => U ≤ B)

omit [Fintype K] [Module.Finite K V] in
theorem ta_mem_thr {D : Finset (Submodule K V)} {U B : Submodule K V} :
    B ∈ ta_thr D U ↔ B ∈ D ∧ U ≤ B := by
  simp [ta_thr]

omit [Fintype K] [Module.Finite K V] in
theorem ta_thr_bot (D : Finset (Submodule K V)) : ta_thr D ⊥ = D := by
  ext B
  simp [ta_mem_thr]

omit [Fintype K] [Module.Finite K V] in
open Classical in
theorem ta_thr_eq_filter (D : Finset (Submodule K V)) {U L : Submodule K V} (h : U ≤ L) :
    ta_thr D L = (ta_thr D U).filter (fun B => L ≤ B) := by
  ext B
  simp only [ta_thr, Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h.trans h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩

omit [Fintype K] [Module.Finite K V] in
theorem ta_thr_subset (D : Finset (Submodule K V)) {U L : Submodule K V} (h : U ≤ L) :
    ta_thr D L ⊆ ta_thr D U := by
  intro B hB
  rw [ta_mem_thr] at hB ⊢
  exact ⟨hB.1, h.trans hB.2⟩

/-- First double count around `U`: each block through `U` contains `theta q (4 - dim U)` members
of `ta_up U`. -/
theorem ta_star_sum (D : Finset (Submodule K V)) (hdim : ∀ B ∈ D, finrank K B = 4)
    (U : Submodule K V) :
    ∑ L ∈ ta_up U, (ta_thr D L).card =
      (ta_thr D U).card * theta (Fintype.card K) (4 - finrank K U) := by
  classical
  have h1 : ∑ L ∈ ta_up U, (ta_thr D L).card =
      ∑ L ∈ ta_up U, ((ta_thr D U).filter (fun B => L ≤ B)).card :=
    Finset.sum_congr rfl fun L hL => by rw [ta_thr_eq_filter D (ta_mem_up.mp hL).2]
  have hterm : ∀ B ∈ ta_thr D U, ((ta_up U).filter (fun L => L ≤ B)).card =
      theta (Fintype.card K) (4 - finrank K U) := by
    intro B hB
    obtain ⟨hBD, hUB⟩ := ta_mem_thr.mp hB
    rw [ta_card_up_le hUB, hdim B hBD]
  rw [h1, ta_sum_mu (ta_thr D U) (ta_up U) (fun B L => L ≤ B), Finset.sum_congr rfl hterm,
    Finset.sum_const, smul_eq_mul]

/-- Second double count around `U`: two different blocks through `U` share
`theta q (dim (B ⊓ B') - dim U)` members of `ta_up U`. -/
theorem ta_star_pairs (D : Finset (Submodule K V)) (U : Submodule K V) :
    ∑ L ∈ ta_up U, (ta_thr D L).card * ((ta_thr D L).card - 1) =
      ∑ p ∈ (ta_thr D U).offDiag,
        theta (Fintype.card K) (finrank K (p.1 ⊓ p.2 : Submodule K V) - finrank K U) := by
  classical
  have h1 : ∑ L ∈ ta_up U, (ta_thr D L).card * ((ta_thr D L).card - 1) =
      ∑ L ∈ ta_up U, ((ta_thr D U).filter (fun B => L ≤ B)).card *
        (((ta_thr D U).filter (fun B => L ≤ B)).card - 1) :=
    Finset.sum_congr rfl fun L hL => by rw [ta_thr_eq_filter D (ta_mem_up.mp hL).2]
  rw [h1, ta_sum_mu_pairs (ta_thr D U) (ta_up U) (fun B L => L ≤ B)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.mp hp
  have hU : U ≤ p.1 ⊓ p.2 := le_inf (ta_mem_thr.mp h1).2 (ta_mem_thr.mp h2).2
  rw [← ta_card_up_le hU]
  congr 1
  ext L
  simp only [Finset.mem_filter, le_inf_iff]

/-! ### Pairs of blocks by the dimension of their intersection -/

omit [Fintype K] in
/-- Two different 4-dimensional subspaces meet in dimension at most 3. -/
theorem ta_finrank_inf_le {B B' : Submodule K V} (hB : finrank K B = 4) (hB' : finrank K B' = 4)
    (hne : B ≠ B') : finrank K (B ⊓ B' : Submodule K V) ≤ 3 := by
  by_contra h
  have e1 : B ⊓ B' = B := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have e2 : B ⊓ B' = B' := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact hne (e1.symm.trans e2)

omit [Fintype K] in
/-- Two 4-dimensional subspaces of a 7-dimensional space meet in dimension at least 1. -/
theorem ta_finrank_inf_ge (hV : finrank K V = 7) {B B' : Submodule K V} (hB : finrank K B = 4)
    (hB' : finrank K B' = 4) : 1 ≤ finrank K (B ⊓ B' : Submodule K V) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq B B'
  have h2 := (B ⊔ B').finrank_le
  omega

open Classical in
/-- The ordered pairs of different members of `S` that meet in dimension `k`. -/
noncomputable def ta_pairs (S : Finset (Submodule K V)) (k : ℕ) :
    Finset (Submodule K V × Submodule K V) :=
  S.offDiag.filter (fun p => finrank K (p.1 ⊓ p.2 : Submodule K V) = k)

omit [Fintype K] [Module.Finite K V] in
theorem ta_mem_pairs {S : Finset (Submodule K V)} {k : ℕ} {p : Submodule K V × Submodule K V} :
    p ∈ ta_pairs S k ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
      finrank K (p.1 ⊓ p.2 : Submodule K V) = k := by
  classical
  simp [ta_pairs, Finset.mem_offDiag, and_assoc]

omit [Fintype K] in
open Classical in
theorem ta_pairs_class (hV : finrank K V = 7) (S : Finset (Submodule K V))
    (hS : ∀ B ∈ S, finrank K B = 4) :
    ∀ p ∈ S.offDiag, finrank K (p.1 ⊓ p.2 : Submodule K V) = 1 ∨
      finrank K (p.1 ⊓ p.2 : Submodule K V) = 2 ∨ finrank K (p.1 ⊓ p.2 : Submodule K V) = 3 := by
  intro p hp
  obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
  have h3 := ta_finrank_inf_le (hS _ h1) (hS _ h2) hne
  have h4 := ta_finrank_inf_ge hV (hS _ h1) (hS _ h2)
  omega

omit [Fintype K] in
open Classical in
/-- A sum over the ordered pairs of different blocks of a function of `dim (B ⊓ B')`. -/
theorem ta_sum_pairs (hV : finrank K V = 7) (S : Finset (Submodule K V))
    (hS : ∀ B ∈ S, finrank K B = 4) (g : ℕ → ℕ) :
    ∑ p ∈ S.offDiag, g (finrank K (p.1 ⊓ p.2 : Submodule K V)) =
      g 1 * (ta_pairs S 1).card + g 2 * (ta_pairs S 2).card + g 3 * (ta_pairs S 3).card :=
  ta_sum_class S.offDiag (fun p => finrank K (p.1 ⊓ p.2 : Submodule K V))
    (ta_pairs_class hV S hS) g

omit [Fintype K] in
/-- The three classes of pairs exhaust the ordered pairs of different blocks. -/
theorem ta_card_pairs (hV : finrank K V = 7) (S : Finset (Submodule K V))
    (hS : ∀ B ∈ S, finrank K B = 4) :
    (ta_pairs S 1).card + (ta_pairs S 2).card + (ta_pairs S 3).card = S.card * (S.card - 1) := by
  classical
  have h := ta_card_class S.offDiag (fun p => finrank K (p.1 ⊓ p.2 : Submodule K V))
    (ta_pairs_class hV S hS)
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at h
  exact h

omit [Fintype K] [Module.Finite K V] in
open Classical in
theorem ta_pairs_thr (D : Finset (Submodule K V)) (x : Submodule K V) (k : ℕ) :
    ta_pairs (ta_thr D x) k = (ta_pairs D k).filter (fun p => x ≤ p.1 ⊓ p.2) := by
  ext p
  simp only [ta_pairs, ta_thr, Finset.mem_filter, Finset.mem_offDiag, le_inf_iff]
  tauto

/-- A pair of blocks meeting in dimension `k` is counted at the `theta q k` points of the
intersection. -/
theorem ta_sum_pairs_points (D : Finset (Submodule K V)) (k : ℕ) :
    ∑ x ∈ ta_up (⊥ : Submodule K V), (ta_pairs (ta_thr D x) k).card =
      (ta_pairs D k).card * theta (Fintype.card K) k := by
  classical
  have h1 : ∑ x ∈ ta_up (⊥ : Submodule K V), (ta_pairs (ta_thr D x) k).card =
      ∑ x ∈ ta_up (⊥ : Submodule K V), ((ta_pairs D k).filter (fun p => x ≤ p.1 ⊓ p.2)).card :=
    Finset.sum_congr rfl fun x _ => by rw [ta_pairs_thr]
  have hterm : ∀ p ∈ ta_pairs D k,
      ((ta_up (⊥ : Submodule K V)).filter (fun x => x ≤ p.1 ⊓ p.2)).card =
        theta (Fintype.card K) k := by
    intro p hp
    rw [ta_card_up_le bot_le, finrank_bot, (ta_mem_pairs.mp hp).2.2.2, Nat.sub_zero]
  rw [h1, ta_sum_mu (ta_pairs D k) (ta_up (⊥ : Submodule K V)) (fun p x => x ≤ p.1 ⊓ p.2),
    Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-! ### Vectors -/

omit [Fintype K] in
/-- A subspace of larger dimension has a vector outside a subspace of smaller dimension. -/
theorem ta_exists_notMem {U W : Submodule K V} (h : finrank K U < finrank K W) :
    ∃ v ∈ W, v ∉ U := by
  by_contra hne
  push Not at hne
  have := Submodule.finrank_mono (show W ≤ U from hne)
  omega

omit [Fintype K] in
/-- If `W` covers `U` in dimension, a vector of `W` outside `U` generates `W` over `U`. -/
theorem ta_sup_span_eq {U W : Submodule K V} (hUW : U ≤ W) (hd : finrank K W = finrank K U + 1)
    {v : V} (hv : v ∈ W) (hvU : v ∉ U) : U ⊔ K ∙ v = W := by
  have hle : U ⊔ K ∙ v ≤ W := sup_le hUW ((Submodule.span_singleton_le_iff_mem v W).mpr hv)
  have hlt : U < U ⊔ K ∙ v := lt_of_le_of_ne le_sup_left (fun h =>
    hvU (h ▸ (le_sup_right : K ∙ v ≤ U ⊔ K ∙ v) (Submodule.mem_span_singleton_self v)))
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

end CqCover
