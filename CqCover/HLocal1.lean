/-
`Hm_all_m.md`, §2, local estimates (L1) and (L2), stated in `V` instead of in the quotient
`Q = V/x` (see the dictionary in `HSetup.lean`).  Everything here holds for `3 ≤ m`.

  slice formulas (the computation inside (L1); for m = 3 this is "the excess inside K is
  e(q+1) + (τ-1) q^2" of `Cq_8_5_2_general.md`, Part 2):
      ε(Q) = Σ_y ε(y)        = X θ_(m-4) + e θ_(2m-4),
      ε(K) = Σ_{y in K} ε(y) = X θ_(m-4) + e θ_(2m-5) + (τ(K) - 1) q^(2m-4);
  these are the note's "ε(Q) = d θ_(2m-4) - θ_(3m-4)" and
  "ε(K) = d θ_(2m-5) + τ q^(2m-4) - θ_(3m-5)" with d = X + 1 + e and (I1);
  (L1)  τ ≤ e + 1, with equality exactly when K contains every point with ε > 0;
  (L2)  Σ_K τ(K) = d θ_(m-1)   and   P(x) = Σ_K τ(τ-1) = Σ_{j ≥ m-1} p_j(x) θ_(j-m+1);
  two consequences used for m = 3 (`dim7_H_all_q.md`, (A) and (B)):
  (A)   if ε(K) would be negative for τ = 0, then τ ≥ 1 for all K, and P ≤ (e+1) Σ_K (τ-1);
  (B)   P ≤ e Σ_K τ.

Index shift: θ_(m-4), θ_(2m-4), θ_(2m-5), θ_(m-1), θ_(j-m+1) of the note are `theta q (m-3)`,
`theta q (2m-3)`, `theta q (2m-4)`, `theta q m`, `theta q (j+2-m)` here (`theta q 0 = 0` at m = 3).
-/
import Mathlib
import CqCover.HSetup
import CqCover.HDegree

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-! ### Helpers -/

omit [Module.Finite K V] in
/-- `ε(L) ≥ 0` for a line `L`: every line lies in a block. -/
theorem hEps_nonneg (c : HConfig K V ι m) {L : Submodule K V} (hL : finrank K L = 2) :
    0 ≤ hEps c L := by
  obtain ⟨i, hi⟩ := c.cover L hL
  have : Nonempty {i : ι // L ≤ c.B i} := ⟨⟨i, hi⟩⟩
  have h : 0 < deg c.B L := Nat.card_pos
  unfold hEps
  omega

/-- The sum of `ε` over a set of lines is the sum of `deg` minus the number of lines. -/
theorem hSum_eps (c : HConfig K V ι m) (s : Finset (Submodule K V)) :
    ∑ L ∈ s, hEps c L = ((∑ L ∈ s, deg c.B L : ℕ) : ℤ) - (s.card : ℤ) := by
  unfold hEps
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_sum]
  simp

/-- There are `theta q (3m-3)` hyperplanes through a point (θ_(3m-4) in the note). -/
theorem hHyp_card (c : HConfig K V ι m) {P : Submodule K V} (hP : finrank K P = 1) :
    (hHyp P).card = theta (Fintype.card K) (3 * m - 3) := by
  classical
  rw [hHyp, card_hyperplanes_ge, c.dimV, hP]
  rfl

/-! ### The slice formulas -/

/-- (L1), total: `ε(Q) = d θ_(2m-4) - θ_(3m-4) = X θ_(m-4) + e θ_(2m-4)`: the sum of `ε` over
all lines through the point `P`. -/
theorem hSlice_total (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    ∑ L ∈ linesIn P ⊤, hEps c L =
      (Fintype.card K : ℤ) ^ m * (theta (Fintype.card K) (m - 3) : ℤ) +
        hExc c P * (theta (Fintype.card K) (2 * m - 3) : ℤ) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  set q := Fintype.card K with hq
  -- every block through `P` contains `theta q (2m-3)` lines through `P`
  have hsum : ∑ L ∈ linesIn P ⊤, deg c.B L = deg c.B P * theta q (3 + 2 * r) := by
    rw [sum_deg_linesIn c.B hP le_top, deg_eq_card, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [top_inf_eq, c.dimB]
    congr 1
    omega
  have hcard : (linesIn P ⊤).card = theta q (6 + 3 * r) := by
    rw [card_linesIn hP le_top, finrank_top, c.dimV]
    congr 1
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
  rw [hSum_eps, hsum, hcard, show 3 + r - 3 = r by omega,
    show 2 * (3 + r) - 3 = 3 + 2 * r by omega]
  unfold hExc
  push_cast
  linear_combination (-1 : ℤ) * h1' + h2'

/-- (L1), hyperplane: "A W_i inside K has θ_(2m-4) points in K, any other θ_(2m-5); so
ε(K) = d θ_(2m-5) + τ q^(2m-4) - θ_(3m-5)", i.e. `X θ_(m-4) + e θ_(2m-5) + (τ - 1) q^(2m-4)`:
the sum of `ε` over the lines through `P` inside a hyperplane `H` through `P`. -/
theorem hSlice_hyp (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (H : Submodule K V) (hH : H ∈ hHyp P) :
    ∑ L ∈ linesIn P H, hEps c L =
      (Fintype.card K : ℤ) ^ m * (theta (Fintype.card K) (m - 3) : ℤ) +
        hExc c P * (theta (Fintype.card K) (2 * m - 4) : ℤ) +
        ((hTau c P H : ℤ) - 1) * (Fintype.card K : ℤ) ^ (2 * m - 4) := by
  classical
  obtain ⟨hH, hPH⟩ := hMem_hyp.mp hH
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  set q := Fintype.card K with hq
  -- a block through `P` contributes `theta q (2m-3)` lines if it lies in `H`, and
  -- `theta q (2m-4)` lines otherwise
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => P ≤ c.B i),
      theta q (finrank K (H ⊓ c.B i : Submodule K V) - 1) =
        theta q (2 + 2 * r) + (if c.B i ≤ H then q ^ (2 + 2 * r) else 0) := by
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
  have hτ : hTau c P H =
      ((Finset.univ.filter (fun i => P ≤ c.B i)).filter (fun i => c.B i ≤ H)).card := by
    rw [hTau_eq_card, Finset.filter_filter]
  have hsum : ∑ L ∈ linesIn P H, deg c.B L =
      deg c.B P * theta q (2 + 2 * r) + hTau c P H * q ^ (2 + 2 * r) := by
    rw [sum_deg_linesIn c.B hP hPH, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, ← deg_eq_card, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, hτ]
  have hcard : (linesIn P H).card = theta q (5 + 3 * r) := by
    rw [card_linesIn hP hPH]
    congr 1
    have := c.dimV
    omega
  have h1 := theta_add q (3 + r) (2 + 2 * r)
  have h2 := theta_add q (3 + r) r
  have h3 := theta_succ q (2 + 2 * r)
  rw [show 3 + r + (2 + 2 * r) = 5 + 3 * r by omega] at h1
  rw [show 3 + r + r = 3 + 2 * r by omega] at h2
  rw [show 2 + 2 * r + 1 = 3 + 2 * r by omega] at h3
  have h1' : (theta q (5 + 3 * r) : ℤ) =
      (theta q (3 + r) : ℤ) + (q : ℤ) ^ (3 + r) * (theta q (2 + 2 * r) : ℤ) := by
    exact_mod_cast h1
  have h2' : (theta q (3 + 2 * r) : ℤ) =
      (theta q (3 + r) : ℤ) + (q : ℤ) ^ (3 + r) * (theta q r : ℤ) := by
    exact_mod_cast h2
  have h3' : (theta q (3 + 2 * r) : ℤ) = (theta q (2 + 2 * r) : ℤ) + (q : ℤ) ^ (2 + 2 * r) := by
    exact_mod_cast h3
  rw [hSum_eps, hsum, hcard, show 3 + r - 3 = r by omega,
    show 2 * (3 + r) - 4 = 2 + 2 * r by omega]
  unfold hExc
  push_cast
  linear_combination (-1 : ℤ) * h1' + h2' - h3'

open Classical in
/-- (L1): "ε(Q) - ε(K) = (d - τ) q^(2m-4) - q^(3m-4)": the sum of `ε` over the lines through `P`
that are NOT inside the hyperplane `H` is `(e + 1 - τ) q^(2m-4)`. -/
theorem hSlice_outside (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (H : Submodule K V) (hH : H ∈ hHyp P) :
    ∑ L ∈ (linesIn P ⊤).filter (fun L => ¬ L ≤ H), hEps c L =
      (hExc c P + 1 - (hTau c P H : ℤ)) * (Fintype.card K : ℤ) ^ (2 * m - 4) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (linesIn P ⊤) (fun L => L ≤ H)
    (fun L => hEps c L)
  have hfilter : (linesIn P ⊤).filter (fun L => L ≤ H) = linesIn P H := by
    ext L
    simp only [Finset.mem_filter, mem_linesIn, le_top, and_true]
    tauto
  rw [hfilter, hSlice_total c P hP, hSlice_hyp c P hP H hH] at hsplit
  have hm := c.hm
  have h3 := theta_succ (Fintype.card K) (2 * m - 4)
  rw [show 2 * m - 4 + 1 = 2 * m - 3 by omega] at h3
  have h3' : (theta (Fintype.card K) (2 * m - 3) : ℤ) =
      (theta (Fintype.card K) (2 * m - 4) : ℤ) + (Fintype.card K : ℤ) ^ (2 * m - 4) := by
    exact_mod_cast h3
  linear_combination hsplit + hExc c P * h3'

/-! ### (L1) -/

/-- **(L1)** "τ ≤ e + 1" ("From 0 ≤ ε(Q) - ε(K) = (d - τ) q^(2m-4) - q^(3m-4) we get
τ ≤ d - X = e + 1"). -/
theorem hTau_le (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (H : Submodule K V) (hH : H ∈ hHyp P) : (hTau c P H : ℤ) ≤ hExc c P + 1 := by
  classical
  have h := hSlice_outside c P hP H hH
  have hnn : 0 ≤ ∑ L ∈ (linesIn P ⊤).filter (fun L => ¬ L ≤ H), hEps c L :=
    Finset.sum_nonneg fun L hL =>
      hEps_nonneg c (mem_linesIn.mp (Finset.mem_filter.mp hL).1).1
  rw [h] at hnn
  have hq : (0 : ℤ) < (Fintype.card K : ℤ) ^ (2 * m - 4) :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := K)) _
  have := nonneg_of_mul_nonneg_left hnn hq
  linarith

/-- **(L1)**, the equality case: "with equality exactly when K contains every point with ε > 0"
("... with equality exactly when ε vanishes outside K").  Here: `τ(H) = e + 1` if and only if
every line through `P` with `ε > 0` lies in `H`. -/
theorem hTau_eq_iff (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (H : Submodule K V) (hH : H ∈ hHyp P) :
    (hTau c P H : ℤ) = hExc c P + 1 ↔ ∀ L ∈ linesIn P ⊤, 0 < hEps c L → L ≤ H := by
  classical
  have h := hSlice_outside c P hP H hH
  have hq : (0 : ℤ) < (Fintype.card K : ℤ) ^ (2 * m - 4) :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := K)) _
  have hnn : ∀ L ∈ (linesIn P ⊤).filter (fun L => ¬ L ≤ H), 0 ≤ hEps c L := fun L hL =>
    hEps_nonneg c (mem_linesIn.mp (Finset.mem_filter.mp hL).1).1
  have hz := Finset.sum_eq_zero_iff_of_nonneg hnn
  rw [h] at hz
  constructor
  · intro heq L hL hpos
    by_contra hLH
    have h0 := hz.mp (by rw [heq]; ring) L (Finset.mem_filter.mpr ⟨hL, hLH⟩)
    omega
  · intro hall
    have h0 : (hExc c P + 1 - (hTau c P H : ℤ)) * (Fintype.card K : ℤ) ^ (2 * m - 4) = 0 := by
      refine hz.mpr fun L hL => ?_
      obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
      have h1 := hEps_nonneg c (mem_linesIn.mp hL1).1
      by_contra hne
      exact hL2 (hall L hL1 (lt_of_le_of_ne h1 (Ne.symm hne)))
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact absurd h1 hq.ne'

/-! ### (L2) -/

/-- **(L2)**, first part: "Σ_K τ(K) = d θ_(m-1) (a (2m-3)-space of Q lies in θ_(m-1)
hyperplanes)".  Here: a block through `P` lies in `theta q m` hyperplanes of `V`, all through
`P`. -/
theorem hTau_sum (c : HConfig K V ι m) (P : Submodule K V) :
    ∑ H ∈ hHyp P, (hTau c P H : ℤ) =
      (deg c.B P : ℤ) * (theta (Fintype.card K) m : ℤ) := by
  classical
  have hm := c.hm
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := hHyp P) (t := Finset.univ.filter (fun i => P ≤ c.B i))
    (r := fun H i => c.B i ≤ H)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  have hl : ∀ H ∈ hHyp P, hTau c P H =
      ((Finset.univ.filter (fun i => P ≤ c.B i)).filter (fun i => c.B i ≤ H)).card := by
    intro H _
    rw [hTau_eq_card, Finset.filter_filter]
  have hr : ∀ i ∈ Finset.univ.filter (fun i => P ≤ c.B i),
      ((hHyp P).filter (fun H => c.B i ≤ H)).card = theta (Fintype.card K) m := by
    intro i hi
    have hPi : P ≤ c.B i := (Finset.mem_filter.mp hi).2
    have e : (hHyp P).filter (fun H => c.B i ≤ H) =
        (hyperplanes K V).filter (fun H => c.B i ≤ H) := by
      ext H
      simp only [hHyp, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, hPi.trans h2⟩, h2⟩
    rw [e, card_hyperplanes_ge, c.dimV, c.dimB]
    congr 1
    omega
  rw [← Nat.cast_sum, Finset.sum_congr rfl hl, hdc, Finset.sum_congr rfl hr, Finset.sum_const,
    smul_eq_mul, ← deg_eq_card]
  push_cast
  ring

/-- **(L2)**, second part: "P(x) := Σ_K τ(K)(τ(K) - 1) = Σ_{j ≥ m-1} p_j(x) θ_(j-m+1): two blocks
through x meeting in dimension j have images spanning a subspace of dimension 4m-5-j, which lies
in θ_(j-m+1) hyperplanes of Q (none for j = m-2)".  Here: for an ordered pair of different
indices `(i, i')` through `P` with `j = dim (B i ⊓ B i')`, the subspace `B i ⊔ B i'` has dimension
`4m-4-j` and lies in `theta q (j+2-m)` hyperplanes of `V` (all through `P`); `j ≥ m-2` by
`hInf_finrank_ge`, so `j + 2 - m` is not truncated; `j = 2m-2` occurs for equal blocks. -/
theorem hPsum_eq (c : HConfig K V ι m) (P : Submodule K V) :
    hPsum c P = ∑ p ∈ hPairs c P,
      (theta (Fintype.card K) (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V) + 2 - m) : ℤ) := by
  classical
  have hm := c.hm
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := hHyp P) (t := hPairs c P)
    (r := fun H (p : ι × ι) => c.B p.1 ≤ H ∧ c.B p.2 ≤ H)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  -- `τ (τ - 1)` is the number of pairs inside `H`
  have hl : ∀ H ∈ hHyp P, (hTau c P H : ℤ) * ((hTau c P H : ℤ) - 1) =
      (((hPairs c P).filter (fun p : ι × ι => c.B p.1 ≤ H ∧ c.B p.2 ≤ H)).card : ℤ) := by
    intro H _
    have e : (hPairs c P).filter (fun p : ι × ι => c.B p.1 ≤ H ∧ c.B p.2 ≤ H) =
        (Finset.univ.filter (fun i => P ≤ c.B i ∧ c.B i ≤ H)).offDiag := by
      ext ⟨i, j⟩
      simp only [hMem_pairs, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [e, Finset.offDiag_card, ← hTau_eq_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  -- a pair lies in `theta q (j + 2 - m)` hyperplanes
  have hr : ∀ p ∈ hPairs c P,
      ((hHyp P).filter (fun H => c.B p.1 ≤ H ∧ c.B p.2 ≤ H)).card =
        theta (Fintype.card K) (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V) + 2 - m) := by
    intro p hp
    obtain ⟨-, hP1, -⟩ := hMem_pairs.mp hp
    have e : (hHyp P).filter (fun H => c.B p.1 ≤ H ∧ c.B p.2 ≤ H) =
        (hyperplanes K V).filter (fun H => c.B p.1 ⊔ c.B p.2 ≤ H) := by
      ext H
      simp only [hHyp, Finset.mem_filter, sup_le_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, hP1.trans h2.1⟩, h2⟩
    rw [e, card_hyperplanes_ge]
    congr 1
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B p.1) (c.B p.2)
    have h2 := hInf_finrank_ge c p.1 p.2
    rw [c.dimB, c.dimB] at h1
    rw [c.dimV]
    omega
  unfold hPsum
  rw [Finset.sum_congr rfl hl, ← Nat.cast_sum, hdc, Finset.sum_congr rfl hr, Nat.cast_sum]

/-! ### Consequences used for m = 3: (A) and (B) of `dim7_H_all_q.md` -/

/-- `Σ_K (τ(K) - 1) = d θ_(m-1) - θ_(3m-4) = e θ_(m-1) - X^2 θ_(m-4)` over the hyperplanes through
`P` (for m = 3 this is "Σ_K (τ - 1) = e θ_2 over the θ_5 hyperplanes"). -/
theorem hTau_sub_one_sum (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    ∑ H ∈ hHyp P, ((hTau c P H : ℤ) - 1) =
      hExc c P * (theta (Fintype.card K) m : ℤ) -
        (Fintype.card K : ℤ) ^ (2 * m) * (theta (Fintype.card K) (m - 3) : ℤ) := by
  classical
  rw [Finset.sum_sub_distrib, hTau_sum, Finset.sum_const, hHyp_card c hP, hDeg_eq]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  have h1 := theta_add (Fintype.card K) (3 + r) (3 + 2 * r)
  have h2 := theta_add (Fintype.card K) (3 + r) r
  rw [show 3 + r + (3 + 2 * r) = 3 * (3 + r) - 3 by omega] at h1
  rw [show 3 + r + r = 3 + 2 * r by omega] at h2
  have h1' : (theta (Fintype.card K) (3 * (3 + r) - 3) : ℤ) =
      (theta (Fintype.card K) (3 + r) : ℤ) +
        (Fintype.card K : ℤ) ^ (3 + r) * (theta (Fintype.card K) (3 + 2 * r) : ℤ) := by
    exact_mod_cast h1
  have h2' : (theta (Fintype.card K) (3 + 2 * r) : ℤ) =
      (theta (Fintype.card K) (3 + r) : ℤ) +
        (Fintype.card K : ℤ) ^ (3 + r) * (theta (Fintype.card K) r : ℤ) := by
    exact_mod_cast h2
  rw [show 3 + r - 3 = r by omega, show (Fintype.card K : ℤ) ^ (2 * (3 + r)) =
    (Fintype.card K : ℤ) ^ (3 + r) * (Fintype.card K : ℤ) ^ (3 + r) by ring]
  simp only [nsmul_eq_mul, mul_one]
  linear_combination (-1 : ℤ) * h1' - (Fintype.card K : ℤ) ^ (3 + r) * h2'

/-- **(A)**, first half (`dim7_H_all_q.md`: "if e(q+1) < q^2 then τ ≥ 1 for all K"; from the
slice formula `ε(K) = X θ_(m-4) + e θ_(2m-5) + (τ-1) q^(2m-4) ≥ 0`).  General `m`: if
`X θ_(m-4) + e θ_(2m-5) < q^(2m-4)` then every hyperplane through `P` contains a block through
`P`.  (For `m = 3` the hypothesis reads `e (q+1) < q^2`; for `m ≥ 4` it is never satisfied.) -/
theorem hTau_pos_of_small (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hsmall : (Fintype.card K : ℤ) ^ m * (theta (Fintype.card K) (m - 3) : ℤ) +
      hExc c P * (theta (Fintype.card K) (2 * m - 4) : ℤ) < (Fintype.card K : ℤ) ^ (2 * m - 4))
    (H : Submodule K V) (hH : H ∈ hHyp P) : 1 ≤ hTau c P H := by
  have h := hSlice_hyp c P hP H hH
  have hnn : 0 ≤ ∑ L ∈ linesIn P H, hEps c L :=
    Finset.sum_nonneg fun L hL => hEps_nonneg c (mem_linesIn.mp hL).1
  rw [h] at hnn
  by_contra h0
  have h0' : hTau c P H = 0 := by omega
  rw [h0'] at hnn
  push_cast at hnn
  linarith

/-- **(A)**, second half (`dim7_H_all_q.md`: "... and P ≤ e(e+1) θ_2").  General `m`: if every
hyperplane through `P` has `τ ≥ 1` (e.g. by `hTau_pos_of_small`), then
`P(x) ≤ (e+1) Σ_K (τ-1) = (e+1) (e θ_(m-1) - X^2 θ_(m-4))`, because `τ ≤ e+1` (L1). -/
theorem hPsum_le_of_tau_pos (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hpos : ∀ H ∈ hHyp P, 1 ≤ hTau c P H) :
    hPsum c P ≤ (hExc c P + 1) *
      (hExc c P * (theta (Fintype.card K) m : ℤ) -
        (Fintype.card K : ℤ) ^ (2 * m) * (theta (Fintype.card K) (m - 3) : ℤ)) := by
  rw [← hTau_sub_one_sum c P hP, Finset.mul_sum]
  unfold hPsum
  refine Finset.sum_le_sum fun H hH => ?_
  have h1 := hTau_le c P hP H hH
  have h2 : (1 : ℤ) ≤ (hTau c P H : ℤ) := by exact_mod_cast hpos H hH
  exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-- **(B)** (`dim7_H_all_q.md`: "always P ≤ e·Σ_K τ = e(eθ_2 + θ_5)").  General `m`:
`P(x) ≤ e Σ_K τ = e d θ_(m-1)`, because `τ - 1 ≤ e` (L1). -/
theorem hPsum_le_exc_mul (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    hPsum c P ≤ hExc c P * ((deg c.B P : ℤ) * (theta (Fintype.card K) m : ℤ)) := by
  rw [← hTau_sum c P, Finset.mul_sum]
  unfold hPsum
  refine Finset.sum_le_sum fun H hH => ?_
  have h1 := hTau_le c P hP H hH
  have h2 : (0 : ℤ) ≤ (hTau c P H : ℤ) := by positivity
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) h2

end CqCover

#print axioms CqCover.hSlice_total
#print axioms CqCover.hSlice_hyp
#print axioms CqCover.hTau_le
#print axioms CqCover.hTau_eq_iff
#print axioms CqCover.hTau_sum
#print axioms CqCover.hPsum_eq
#print axioms CqCover.hTau_pos_of_small
#print axioms CqCover.hPsum_le_of_tau_pos
#print axioms CqCover.hPsum_le_exc_mul
