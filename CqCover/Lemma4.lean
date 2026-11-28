/-
Lemma 4 of `Cq_family_general_m.md` (§4, the slice formula), stated in `V` instead of in the
quotient `Q = V/x`:

  points y of Q            ↔  lines L of V through x
  ε(y)                     ↔  `eps c L = μ(L) - 1`  (μ(L) = number of blocks containing L)
  hyperplanes K of Q       ↔  hyperplanes H of V through x
  τ (W_i inside K)         ↔  number of blocks through x inside H

  Σ_y ε(y) = q^m θ_(m-3) + e θ_(2m-3),
  ε(K) = q^m θ_(m-4) + e θ_(2m-4) + τ q^(2m-3)      for every hyperplane K of Q.

Index shift: θ_(m-3), θ_(2m-3), θ_(m-4), θ_(2m-4) of the note are `theta q (m-2)`,
`theta q (2m-2)`, `theta q (m-3)`, `theta q (2m-3)` here (`theta q 0 = 0` at m = 3).
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.ExcessAux
import CqCover.Lemma2Aux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

open Classical in
/-- The lines through `P` inside `W` (2-dimensional `L` with `P ≤ L ≤ W`). -/
noncomputable def linesIn (P W : Submodule K V) : Finset (Submodule K V) :=
  Finset.univ.filter (fun L => finrank K L = 2 ∧ P ≤ L ∧ L ≤ W)

/-- `ε = μ(L) - 1` for a line `L`: one less than the number of blocks containing it. -/
noncomputable def eps (c : Config K V ι m) (L : Submodule K V) : ℤ := (deg c.B L : ℤ) - 1

/-! ### Helper lemmas: lines through a point inside a subspace -/

theorem mem_linesIn {P W L : Submodule K V} :
    L ∈ linesIn P W ↔ finrank K L = 2 ∧ P ≤ L ∧ L ≤ W := by
  simp [linesIn]

open Classical in
/-- The lines through the point `P` inside `W` that also lie in `X`, for `P ≤ W` and `P ≤ X`:
there are `theta q (dim (W ⊓ X) - 1)` of them. -/
theorem card_linesIn_filter_le {P W X : Submodule K V} (hP : finrank K P = 1) (hW : P ≤ W)
    (hX : P ≤ X) :
    ((linesIn P W).filter (fun L => L ≤ X)).card =
      theta (Fintype.card K) (finrank K (W ⊓ X : Submodule K V) - 1) := by
  rw [← card_linesThrough_le hP (le_inf hW hX)]
  congr 1
  ext L
  simp only [linesIn, linesThrough, Finset.mem_filter, Finset.mem_univ, true_and, le_inf_iff]
  tauto

open Classical in
/-- A subspace `X` that does not contain `P` contains no line through `P`. -/
theorem linesIn_filter_le_eq_empty {P W X : Submodule K V} (hX : ¬ P ≤ X) :
    (linesIn P W).filter (fun L => L ≤ X) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun L hL hLX => hX ?_
  exact (mem_linesIn.mp hL).2.1.trans hLX

/-- The number of lines through the point `P` inside a subspace `W` through `P`. -/
theorem card_linesIn {P W : Submodule K V} (hP : finrank K P = 1) (hW : P ≤ W) :
    (linesIn P W).card = theta (Fintype.card K) (finrank K W - 1) := by
  classical
  have h := card_linesIn_filter_le hP hW hW
  rw [inf_idem] at h
  rw [← h]
  congr 1
  exact (Finset.filter_true_of_mem fun L hL => (mem_linesIn.mp hL).2.2).symm

open Classical in
/-- Double count: the sum of `deg` over the lines through the point `P` inside `W` is the sum,
over the indices `i` with `P ≤ B i`, of the number `theta q (dim (W ⊓ B i) - 1)` of lines through
`P` inside `W ⊓ B i`. -/
theorem sum_deg_linesIn (B : ι → Submodule K V) {P W : Submodule K V} (hP : finrank K P = 1)
    (hW : P ≤ W) :
    ∑ L ∈ linesIn P W, deg B L =
      ∑ i ∈ Finset.univ.filter (fun i => P ≤ B i),
        theta (Fintype.card K) (finrank K (W ⊓ B i : Submodule K V) - 1) := by
  rw [sum_deg_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact card_linesIn_filter_le hP hW h
  · rw [linesIn_filter_le_eq_empty h, Finset.card_empty]

/-- The sum of `ε` over the lines through `P` inside `W` is the sum of `deg` minus the number of
lines. -/
theorem sum_eps_linesIn (c : Config K V ι m) (P W : Submodule K V) :
    ∑ L ∈ linesIn P W, eps c L =
      ((∑ L ∈ linesIn P W, deg c.B L : ℕ) : ℤ) - ((linesIn P W).card : ℤ) := by
  unfold eps
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_sum]
  simp

/-! ### Lemma 4 -/

/-- Lemma 4, total: the sum of `ε` over all lines through a point. -/
theorem slice_total (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    ∑ L ∈ linesIn P ⊤, eps c L =
      (Fintype.card K : ℤ) ^ m * (theta (Fintype.card K) (m - 2) : ℤ) +
        exc c P * (theta (Fintype.card K) (2 * m - 2) : ℤ) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  set q := Fintype.card K with hq
  -- every block through `P` contains `theta q (2m-2)` lines through `P`
  have hsum : ∑ L ∈ linesIn P ⊤, deg c.B L = deg c.B P * theta q (4 + 2 * r) := by
    rw [sum_deg_linesIn c.B hP le_top, deg_eq_card, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [top_inf_eq, c.dimB]
    congr 1
    omega
  have hcard : (linesIn P ⊤).card = theta q (7 + 3 * r) := by
    rw [card_linesIn hP le_top, finrank_top, c.dimV]
    congr 1
    omega
  have h1 := theta_add q (3 + r) (4 + 2 * r)
  have h2 := theta_add q (3 + r) (1 + r)
  rw [show 3 + r + (4 + 2 * r) = 7 + 3 * r by omega] at h1
  rw [show 3 + r + (1 + r) = 4 + 2 * r by omega] at h2
  have h1' : (theta q (7 + 3 * r) : ℤ) =
      (theta q (3 + r) : ℤ) + (q : ℤ) ^ (3 + r) * (theta q (4 + 2 * r) : ℤ) := by
    exact_mod_cast h1
  have h2' : (theta q (4 + 2 * r) : ℤ) =
      (theta q (3 + r) : ℤ) + (q : ℤ) ^ (3 + r) * (theta q (1 + r) : ℤ) := by
    exact_mod_cast h2
  rw [sum_eps_linesIn, hsum, hcard, show 3 + r - 2 = 1 + r by omega,
    show 2 * (3 + r) - 2 = 4 + 2 * r by omega]
  unfold exc
  push_cast
  linear_combination (-1 : ℤ) * h1' + h2'

/-- Lemma 4, hyperplane: the sum of `ε` over the lines through a point inside a hyperplane `H`
through the point, where `τ` is the number of blocks through the point that lie inside `H`. -/
theorem slice_hyperplane (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (H : Submodule K V) (hH : finrank K H + 1 = finrank K V) (hPH : P ≤ H) :
    ∑ L ∈ linesIn P H, eps c L =
      (Fintype.card K : ℤ) ^ m * (theta (Fintype.card K) (m - 3) : ℤ) +
        exc c P * (theta (Fintype.card K) (2 * m - 3) : ℤ) +
        (Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H} : ℤ) * (Fintype.card K : ℤ) ^ (2 * m - 3) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  set q := Fintype.card K with hq
  -- a block through `P` contributes `theta q (2m-2)` lines if it lies in `H`, and
  -- `theta q (2m-3)` lines otherwise
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => P ≤ c.B i),
      theta q (finrank K (H ⊓ c.B i : Submodule K V) - 1) =
        theta q (3 + 2 * r) + (if c.B i ≤ H then q ^ (3 + 2 * r) else 0) := by
    intro i _
    have hd := c.dimB i
    split_ifs with h
    · rw [inf_eq_right.mpr h, ← theta_succ]
      congr 1
      omega
    · have h3 := finrank_inf_hyperplane hH h
      rw [inf_comm, add_zero]
      congr 1
      omega
  have hτ : Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H} =
      ((Finset.univ.filter (fun i => P ≤ c.B i)).filter (fun i => c.B i ≤ H)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  have hsum : ∑ L ∈ linesIn P H, deg c.B L =
      deg c.B P * theta q (3 + 2 * r) +
        Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H} * q ^ (3 + 2 * r) := by
    rw [sum_deg_linesIn c.B hP hPH, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, ← deg_eq_card, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, hτ]
  have hcard : (linesIn P H).card = theta q (6 + 3 * r) := by
    rw [card_linesIn hP hPH]
    congr 1
    have := c.dimV
    omega
  have h1 := theta_add q (3 + r) (3 + 2 * r)
  have h2 := theta_add q (3 + r) r
  rw [show 3 + r + (3 + 2 * r) = 6 + 3 * r by omega] at h1
  rw [show 3 + r + r = 3 + 2 * r by omega] at h2
  have h1' : (theta q (6 + 3 * r) : ℤ) =
      (theta q (3 + r) : ℤ) + (q : ℤ) ^ (3 + r) * (theta q (3 + 2 * r) : ℤ) := by
    exact_mod_cast h1
  have h2' : (theta q (3 + 2 * r) : ℤ) =
      (theta q (3 + r) : ℤ) + (q : ℤ) ^ (3 + r) * (theta q r : ℤ) := by
    exact_mod_cast h2
  rw [sum_eps_linesIn, hsum, hcard, show 3 + r - 3 = r by omega,
    show 2 * (3 + r) - 3 = 3 + 2 * r by omega]
  unfold exc
  push_cast
  linear_combination (-1 : ℤ) * h1' + h2'

end CqCover

#print axioms CqCover.slice_total
#print axioms CqCover.slice_hyperplane
