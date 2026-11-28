/-
Tools for Lemma 3 of `Cq_family_general_m.md` (§3, Counting).

  * `card_hyperplanes_ge`, `card_points_le`: the hyperplanes through a subspace and the points of a
    subspace as cardinalities of `Finset.filter`s;
  * `tIn_eq_card`, `sum_tIn`, `sum_deg`: `tIn` as a filter and the two exchanges of summation;
  * `mOf_eq`: `m_W = Σ_i θ(n - dim (W ⊔ B_i)) - q θ(n - dim W)`;
  * `excOn_eq`: `e(S) = Σ_i θ(dim (S ⊓ B_i)) - (q^m + 1) θ(dim S)`;
  * `sum_mOf_points`: `Σ_{y in Z} m_y = θ(dim Z) m_Z + θ(dim Z - 1) (m_⊥ - m_Z)`;
  * the arithmetic identities between the numbers `theta` that Lemma 3 uses.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.ExcessAux

open Module Finset

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

-- `mem_points` and `excOn_eq` are the ones of `ExcessAux`.

theorem mem_hyperplanes {H : Submodule K V} :
    H ∈ hyperplanes K V ↔ finrank K H + 1 = finrank K V := by
  simp [hyperplanes]

open Classical in
/-- A subspace `W` lies in `theta q (dim V - dim W)` hyperplanes. -/
theorem card_hyperplanes_ge (W : Submodule K V) :
    ((hyperplanes K V).filter (fun H => W ≤ H)).card =
      theta (Fintype.card K) (finrank K V - finrank K W) := by
  have key := card_hyperplanes_between (le_top : W ≤ ⊤)
  rw [finrank_top] at key
  rw [← key, Nat.card_eq_fintype_card, Fintype.card_subtype, hyperplanes, Finset.filter_filter]
  congr 1
  ext H
  simp

open Classical in
/-- A subspace `S` has `theta q (dim S)` points. -/
theorem card_points_le (S : Submodule K V) :
    ((points K V).filter (fun P => P ≤ S)).card = theta (Fintype.card K) (finrank K S) := by
  rw [← card_points S, Nat.card_eq_fintype_card, Fintype.card_subtype, points,
    Finset.filter_filter]

omit [Module.Finite K V] in
open Classical in
/-- `tIn` as the cardinality of a filter. -/
theorem tIn_eq_card (c : Config K V ι m) (H : Submodule K V) :
    tIn c H = (univ.filter (fun i => c.B i ≤ H)).card := by
  rw [tIn, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Module.Finite K V] in
open Classical in
/-- Exchange of summation: blocks inside the members of a set of subspaces. -/
theorem sum_tIn (c : Config K V ι m) (𝓗 : Finset (Submodule K V)) :
    ∑ H ∈ 𝓗, tIn c H = ∑ i : ι, (𝓗.filter (fun H => c.B i ≤ H)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝓗) (t := (univ : Finset ι)) (r := fun H i => c.B i ≤ H)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun H _ => tIn_eq_card c H

omit [Module.Finite K V] in
open Classical in
/-- Exchange of summation: blocks through the members of a set of subspaces. -/
theorem sum_deg (c : Config K V ι m) (𝓟 : Finset (Submodule K V)) :
    ∑ P ∈ 𝓟, deg c.B P = ∑ i : ι, (𝓟.filter (fun P => P ≤ c.B i)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝓟) (t := (univ : Finset ι)) (r := fun P i => P ≤ c.B i)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun P _ => deg_eq_card c.B P

/-- `m_W = Σ_i θ(n - dim (W ⊔ B_i)) - q θ(n - dim W)`. -/
theorem mOf_eq (c : Config K V ι m) (W : Submodule K V) :
    mOf c W =
      ∑ i : ι, (theta (Fintype.card K)
        (finrank K V - finrank K (W ⊔ c.B i : Submodule K V)) : ℤ) -
      (Fintype.card K : ℤ) * (theta (Fintype.card K) (finrank K V - finrank K W) : ℤ) := by
  classical
  rw [mOf]
  simp only [uOf]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_hyperplanes_ge, ← Nat.cast_sum, sum_tIn]
  simp only [Finset.filter_filter, ← sup_le_iff, card_hyperplanes_ge, nsmul_eq_mul]
  push_cast
  ring

omit [Fintype K] in
/-- A hyperplane that does not contain `Z` meets it in a hyperplane of `Z`. -/
theorem finrank_inf_of_not_le {Z H : Submodule K V} (hH : finrank K H + 1 = finrank K V)
    (hZ : ¬ Z ≤ H) : finrank K (Z ⊓ H : Submodule K V) + 1 = finrank K Z := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Z H
  have h2 : Z ⊔ H = ⊤ := by
    by_contra hne
    have hlt : finrank K (Z ⊔ H : Submodule K V) < finrank K V :=
      Submodule.finrank_lt hne
    have h3 : H = Z ⊔ H := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    exact hZ (h3 ▸ le_sup_left)
  rw [h2, finrank_top] at h1
  omega

open Classical in
/-- Exchange of summation: `Σ_{y in Z} m_y = Σ_H u_H · (number of points of Z ⊓ H)`. -/
theorem sum_mOf_points_aux (c : Config K V ι m) (Z : Submodule K V) :
    ∑ P ∈ (points K V).filter (fun P => P ≤ Z), mOf c P =
      ∑ H ∈ hyperplanes K V,
        uOf c H * (theta (Fintype.card K) (finrank K (Z ⊓ H : Submodule K V)) : ℤ) := by
  simp only [mOf]
  rw [Finset.sum_comm' (s' := fun H => (points K V).filter (fun P => P ≤ Z ⊓ H))
    (t' := hyperplanes K V)]
  · refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_const, card_points_le, nsmul_eq_mul, mul_comm]
  · intro P H
    simp only [Finset.mem_filter, le_inf_iff]
    tauto

open Classical in
/-- `Σ_{y in Z} m_y = θ(dim Z) m_Z + θ(dim Z - 1) (m_⊥ - m_Z)`. -/
theorem sum_mOf_points (c : Config K V ι m) (Z : Submodule K V) :
    ∑ P ∈ (points K V).filter (fun P => P ≤ Z), mOf c P =
      (theta (Fintype.card K) (finrank K Z) : ℤ) * mOf c Z +
        (theta (Fintype.card K) (finrank K Z - 1) : ℤ) * (mOf c ⊥ - mOf c Z) := by
  rw [sum_mOf_points_aux]
  have hbot : mOf c ⊥ = ∑ H ∈ hyperplanes K V, uOf c H := by
    rw [mOf]
    congr 1
    exact Finset.filter_true_of_mem fun H _ => bot_le
  have hsplit := Finset.sum_filter_add_sum_filter_not (hyperplanes K V) (fun H => Z ≤ H)
    (fun H => uOf c H)
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (hyperplanes K V) (fun H => Z ≤ H)
    (fun H => uOf c H * (theta (Fintype.card K) (finrank K (Z ⊓ H : Submodule K V)) : ℤ))
  have e1 : ∑ H ∈ (hyperplanes K V).filter (fun H => Z ≤ H),
      uOf c H * (theta (Fintype.card K) (finrank K (Z ⊓ H : Submodule K V)) : ℤ) =
      (theta (Fintype.card K) (finrank K Z) : ℤ) * mOf c Z := by
    rw [mOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [inf_eq_left.mpr (Finset.mem_filter.mp hH).2, mul_comm]
  have e2 : ∑ H ∈ (hyperplanes K V).filter (fun H => ¬ Z ≤ H),
      uOf c H * (theta (Fintype.card K) (finrank K (Z ⊓ H : Submodule K V)) : ℤ) =
      (theta (Fintype.card K) (finrank K Z - 1) : ℤ) *
        ∑ H ∈ (hyperplanes K V).filter (fun H => ¬ Z ≤ H), uOf c H := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH
    have h := finrank_inf_of_not_le (mem_hyperplanes.mp hH1) hH2
    rw [show finrank K (Z ⊓ H : Submodule K V) = finrank K Z - 1 by omega, mul_comm]
  have e3 : ∑ H ∈ (hyperplanes K V).filter (fun H => ¬ Z ≤ H), uOf c H = mOf c ⊥ - mOf c Z := by
    rw [hbot, ← hsplit, mOf]
    ring
  rw [← hsplit2, e1, e2, e3]

end CqCover
