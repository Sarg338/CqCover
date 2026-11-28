/-
Lemma 8 of `Cq_family_general_m.md` (§8, full subspaces).

A full subspace is an (m-1)-space of the form Z(x) for a light point x (a point of excess 0):
the blocks through x are exactly the blocks containing Z(x), and two of them with different
indices meet exactly in Z(x) and span V (remark (1b)).

(a) Two different full subspaces have no point in common.
(b) For every full subspace Z, e(Z) ≥ q^(m-1) - q.

Lemma 7 (m_B ≥ 1 for every block) enters (b) as the explicit hypothesis `h7`, so that this file
does not depend on the file of Lemma 7; `Conclusion.lean` supplies it.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Excess
import CqCover.Lemma2
import CqCover.Lemma3
import CqCover.Lemma3b

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- `Z` is a full subspace: `Z = Z(x)` for some light point `x`. -/
def IsFull (c : Config K V ι m) (Z : Submodule K V) : Prop :=
  finrank K Z = m - 1 ∧
    (∃ P : Submodule K V, finrank K P = 1 ∧ P ≤ Z ∧ exc c P = 0 ∧
      ∀ i : ι, P ≤ c.B i ↔ Z ≤ c.B i) ∧
    ∀ i j : ι, i ≠ j → Z ≤ c.B i → Z ≤ c.B j → c.B i ⊓ c.B j = Z ∧ c.B i ⊔ c.B j = ⊤

/-- Every light point lies in a full subspace (remark (1b)). -/
theorem exists_full (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hlight : exc c P = 0) : ∃ Z : Submodule K V, IsFull c Z ∧ P ≤ Z := by
  obtain ⟨Z, hZ, hPZ, hiff, hpair⟩ := light_blocks c P hP hlight
  exact ⟨Z, ⟨hZ, ⟨P, hP, hPZ, hlight, hiff⟩, hpair⟩, hPZ⟩

omit [Module.Finite K V] in
open Classical in
/-- The indices of the blocks containing a full subspace number `q^m + 1` (remark (1b)). -/
theorem l8_card_full (c : Config K V ι m) {Z : Submodule K V} (hZ : IsFull c Z) :
    (Finset.univ.filter (fun i : ι => Z ≤ c.B i)).card = Fintype.card K ^ m + 1 := by
  obtain ⟨_, ⟨P, _, _, hlight, hiff⟩, _⟩ := hZ
  rw [← deg_of_exc_eq_zero hlight, deg_eq_card]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => (hiff i).symm)

/-- `q^2 + q - 1 < q^m` for `q ≥ 2`, `m ≥ 3`. -/
theorem l8_pow_gt (q : ℤ) (hq : 2 ≤ q) (m : ℕ) (hm : 3 ≤ m) : q ^ 2 + q - 1 < q ^ m := by
  have h3 : q ^ 3 ≤ q ^ m := pow_le_pow_right₀ (by linarith) hm
  have h2 : 2 * q ≤ q ^ 2 := by nlinarith
  have h4 : 2 * q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
  linarith

/-- The arithmetic of Lemma 8(b): from `q^m + 1 ≤ q (q + 1 + e)` follows `q^(m-1) - q ≤ e`
(integers). -/
theorem l8_excess_arith (q e : ℤ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m)
    (h : q ^ m + 1 ≤ q * (q + 1 + e)) : q ^ (m - 1) - q ≤ e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k - 1 = k by omega]
  have hp : q ^ (1 + k) = q * q ^ k := by ring
  rw [hp] at h
  by_contra hcon
  rw [not_le] at hcon
  have h1 : q + 1 + e ≤ q ^ k := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hq.le
  linarith

/-- Lemma 8(a): two different full subspaces have no point in common. -/
theorem full_disjoint (c : Config K V ι m) (hH : HypothesisH K m) {Z Z' : Submodule K V}
    (hZ : IsFull c Z) (hZ' : IsFull c Z') (hne : Z ≠ Z') (P : Submodule K V)
    (hP : finrank K P = 1) (h1 : P ≤ Z) (h2 : P ≤ Z') : False := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcZ := l8_card_full c hZ
  have hcZ' := l8_card_full c hZ'
  -- at most one index has a block containing both `Z` and `Z'`
  have hinter : ((Finset.univ.filter (fun i : ι => Z ≤ c.B i)) ∩
      (Finset.univ.filter (fun i : ι => Z' ≤ c.B i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at ha hb
    have e1 := (hZ.2.2 a b hab ha.1.2 hb.1.2).1
    have e2 := (hZ'.2.2 a b hab ha.2.2 hb.2.2).1
    exact hne (e1.symm.trans e2)
  -- all these blocks pass through `P`
  have hsub : (Finset.univ.filter (fun i : ι => Z ≤ c.B i)) ∪
      (Finset.univ.filter (fun i : ι => Z' ≤ c.B i)) ⊆
      Finset.univ.filter (fun i : ι => P ≤ c.B i) := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    rcases hi with hi | hi
    · exact ⟨Finset.mem_univ _, h1.trans hi.2⟩
    · exact ⟨Finset.mem_univ _, h2.trans hi.2⟩
  have hcard := Finset.card_le_card hsub
  rw [← deg_eq_card] at hcard
  have hui := Finset.card_union_add_card_inter (Finset.univ.filter (fun i : ι => Z ≤ c.B i))
    (Finset.univ.filter (fun i : ι => Z' ≤ c.B i))
  have hdeg : 2 * (Fintype.card K ^ m + 1) ≤ deg c.B P + 1 := by omega
  have hdegZ : 2 * ((Fintype.card K : ℤ) ^ m + 1) ≤ (deg c.B P : ℤ) + 1 := by
    exact_mod_cast hdeg
  have hexc := exc_le c hH P hP
  unfold exc at hexc
  have hgt := l8_pow_gt (Fintype.card K : ℤ) (by exact_mod_cast hq) m c.hm
  linarith

/-- Lemma 8(b): a full subspace carries excess at least `q^(m-1) - q`.  `h7` is Lemma 7. -/
theorem full_excess (c : Config K V ι m) (h7 : ∀ i : ι, 1 ≤ mOf c (c.B i)) {Z : Submodule K V}
    (hZ : IsFull c Z) :
    (Fintype.card K : ℤ) ^ (m - 1) - (Fintype.card K : ℤ) ≤ excOn c Z := by
  classical
  have hcF := l8_card_full c hZ
  have hcard : Nat.card {i : ι // Z ≤ c.B i} = Fintype.card K ^ m + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hcF
  have hsum := sum_mOf_blocks c Z hZ.1 hcard (fun i j hij hi hj => (hZ.2.2 i j hij hi hj).2)
  have hsmall := mOf_small c Z hZ.1
  rw [← Finset.sum_filter] at hsum
  have hge : ∑ _i ∈ Finset.univ.filter (fun i : ι => Z ≤ c.B i), (1 : ℤ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : ι => Z ≤ c.B i), mOf c (c.B i) :=
    Finset.sum_le_sum fun i _ => h7 i
  rw [Finset.sum_const, hcF, hsum, hsmall, nsmul_eq_mul, mul_one] at hge
  push_cast at hge
  have hm := c.hm
  exact l8_excess_arith (Fintype.card K : ℤ) (excOn c Z) (by exact_mod_cast Fintype.card_pos) m
    (by omega) hge

end CqCover

#print axioms CqCover.full_disjoint
#print axioms CqCover.full_excess
