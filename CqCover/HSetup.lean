/-
The hypothesis (H_m): setting and definitions for `Hm_all_m.md` (Theorem H).
This file contains definitions and a few proved basic facts only.

Setting (§1 of the note).  `V` has dimension `3m-2` over the field `K` with `q` elements, the blocks
are an INDEXED family `B : ι → Submodule K V` of `(2m-2)`-dimensional subspaces such that every
line lies in a block, and there are exactly `b = q^(2m) + q^m + q^3 + q^2` indices (`hBlocks`).
Repetitions are allowed (the note takes different blocks; "two different blocks" becomes "two
different indices" everywhere, and `dim (B i ⊓ B i')` then ranges over `m-2, ..., 2m-2`).
The structure asks for `3 ≤ m` only: the geometric part (degrees, identity (1), (L1)-(L5), the
three ranges) holds for `m = 3` as well; `4 ≤ m` enters only through the certified inequalities
(`HIneq.lean`) and the final assembly (`HMain.lean`).

Index convention (see `Theta.lean`): `theta q j` is the number of points of a `j`-dimensional
space, i.e. the note's θ_(j-1).  Dictionary for this part (X = q^m):

  note                      here
  θ_(3m-3)  points of V     `theta q (3m-2)`
  θ_(2m-3)  points of B     `theta q (2m-2)`
  θ_(3m-4), θ_(2m-4)        `theta q (3m-3)`, `theta q (2m-3)`   lines through a point (in V, in B)
  θ_(m-1), θ_m              `theta q m`, `theta q (m+1)`
  θ_(m-2), θ_(m-3)          `theta q (m-1)`, `theta q (m-2)`
  θ_(j-1), θ_(j-m+1)        `theta q j`, `theta q (j+2-m)`       for j = dim (B ⊓ B')

Nothing is done in the quotient `Q = V/x`.  For a point `P` of `V` (the note's x):

  note (in Q = V/x)                  here (in V)
  points y of Q                      lines `L` of `V` through `P`:  `L ∈ linesIn P ⊤`
  ε(y)                               `hEps c L = (number of indices i with L ≤ B i) - 1`
  hyperplanes K of Q                 hyperplanes `H` of `V` through `P`:  `H ∈ hHyp P`
  τ(K)                               `hTau c P H = number of indices i with P ≤ B i ≤ H`
  an s-space Y of Q                  an (s+1)-dimensional subspace of `V` through `P`
  e(x), d = deg(x)                   `hExc c P` (in ℤ), `deg c.B P`
  p_j(x), D_e = d(d-1)               `hPairs c P`: ordered pairs of different indices through `P`
  ω_j                                `hOmega q m j = 1 - theta q (m-2) / theta q j`     (in ℚ)
  M(x)                               `hMsum c P`   (in ℚ)
  P(x) = Σ_K τ(τ-1)                  `hPsum c P`   (in ℤ)
  T                                  `hTcount c P` (number of `H ∈ hHyp P` with τ = e + 1)
  E', R'                             `hEp q m`, `hRp q m`   (in ℚ)
  ω', ω'', μ, λ                      `hOm0 q m`, `hOm1 q m`, `hMu q m`, `hLam q m`
  A, B, C, C_3, C_4                  `hConstA`, `hConstB`, `hConstC`, `hConstC3`, `hConstC4`
-/
import Mathlib
import CqCover.Spec
import CqCover.Theta
import CqCover.Count
import CqCover.Setup
import CqCover.Lemma1Aux
import CqCover.Part1Defs
import CqCover.ExcessAux
import CqCover.Lemma2Aux
import CqCover.Lemma3Aux
import CqCover.Lemma4

open Module

namespace CqCover

/-! ### The setting -/

/-- `b = X^2 + X + q^3 + q^2` with `X = q^m`: the number of blocks to be excluded. -/
def hBlocks (q m : ℕ) : ℕ := q ^ (2 * m) + q ^ m + q ^ 3 + q ^ 2

/-- The setting of Theorem H: `b = q^(2m) + q^m + q^3 + q^2` blocks (an indexed family,
repetitions allowed) of dimension `2m-2` covering the lines of a space of dimension `3m-2`.
Only `3 ≤ m` is required here. -/
structure HConfig (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V] [Module K V]
    (ι : Type*) [Fintype ι] (m : ℕ) where
  /-- the blocks -/
  B : ι → Submodule K V
  hm : 3 ≤ m
  dimV : finrank K V = 3 * m - 2
  dimB : ∀ i, finrank K (B i) = 2 * m - 2
  cover : ∀ L : Submodule K V, finrank K L = 2 → ∃ i, L ≤ B i
  card : Fintype.card ι = hBlocks (Fintype.card K) m

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-! ### Quantities at a point -/

/-- The excess `e(x) = deg(x) - (q^m + 1)` of a point (an integer; `≥ 0` by `hExc_nonneg`). -/
noncomputable def hExc (c : HConfig K V ι m) (P : Submodule K V) : ℤ :=
  (deg c.B P : ℤ) - ((Fintype.card K : ℤ) ^ m + 1)

/-- `ε` of a line `L`: one less than the number of indices `i` with `L ≤ B i`. -/
noncomputable def hEps (c : HConfig K V ι m) (L : Submodule K V) : ℤ := (deg c.B L : ℤ) - 1

/-- `τ`: the number of indices `i` with `P ≤ B i ≤ H`. -/
noncomputable def hTau (c : HConfig K V ι m) (P H : Submodule K V) : ℕ :=
  Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H}

open Classical in
/-- The hyperplanes of `V` through `P` (the hyperplanes of the note's `Q = V/x`). -/
noncomputable def hHyp (P : Submodule K V) : Finset (Submodule K V) :=
  (hyperplanes K V).filter (fun H => P ≤ H)

open Classical in
/-- The ordered pairs of different indices of blocks through `P`. -/
noncomputable def hPairs (c : HConfig K V ι m) (P : Submodule K V) : Finset (ι × ι) :=
  Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2 ∧ P ≤ c.B p.1 ∧ P ≤ c.B p.2)

/-- `ω_j = 1 - θ_(m-3)/θ_(j-1)`, i.e. `1 - theta q (m-2) / theta q j`. -/
def hOmega (q m j : ℕ) : ℚ := 1 - (theta q (m - 2) : ℚ) / (theta q j : ℚ)

/-- `M(x) = Σ ω_j` over the ordered pairs of different indices through `P`, `j` being the
dimension of the intersection of the two blocks (the pairs with `j = m-2` contribute 0). -/
noncomputable def hMsum (c : HConfig K V ι m) (P : Submodule K V) : ℚ :=
  ∑ p ∈ hPairs c P,
    hOmega (Fintype.card K) m (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V))

/-- `P(x) = Σ_K τ(K) (τ(K) - 1)` over the hyperplanes through `P`. -/
noncomputable def hPsum (c : HConfig K V ι m) (P : Submodule K V) : ℤ :=
  ∑ H ∈ hHyp P, (hTau c P H : ℤ) * ((hTau c P H : ℤ) - 1)

open Classical in
/-- `T`: the number of hyperplanes through `P` with `τ = e + 1`. -/
noncomputable def hTcount (c : HConfig K V ι m) (P : Submodule K V) : ℕ :=
  ((hHyp P).filter (fun H => (hTau c P H : ℤ) = hExc c P + 1)).card

/-! ### The constants (rational numbers depending on `q` and `m`; `X = q^m`) -/

/-- `E' = q^3 θ_(2m-3) - q - 1`. -/
def hEp (q m : ℕ) : ℚ := (q : ℚ) ^ 3 * (theta q (2 * m - 2) : ℚ) - (q : ℚ) - 1

/-- `R' = θ_(3m-3) X (X+1) + (2X+1) E' - θ_(m-3) b (b-1)`. -/
def hRp (q m : ℕ) : ℚ :=
  (theta q (3 * m - 2) : ℚ) * ((q : ℚ) ^ m * ((q : ℚ) ^ m + 1)) +
    (2 * (q : ℚ) ^ m + 1) * hEp q m -
    (theta q (m - 2) : ℚ) * ((hBlocks q m : ℚ) * ((hBlocks q m : ℚ) - 1))

/-- `ω' = f(1) = q^(m-2)/θ_(m-2)`. -/
def hOm0 (q m : ℕ) : ℚ := (q : ℚ) ^ (m - 2) / (theta q (m - 1) : ℚ)

/-- `ω'' = f(q+1) = q^(m-2) (q+1)/θ_(m-1)`. -/
def hOm1 (q m : ℕ) : ℚ := (q : ℚ) ^ (m - 2) * ((q : ℚ) + 1) / (theta q m : ℚ)

/-- `μ = (ω'' - ω')/q`. -/
def hMu (q m : ℕ) : ℚ := (hOm1 q m - hOm0 q m) / (q : ℚ)

/-- `λ = ω' - μ`. -/
def hLam (q m : ℕ) : ℚ := hOm0 q m - hMu q m

/-- `f(t) = q^(m-2) t / (θ_(m-3) + q^(m-2) t)`; `ω_j = f(θ_(j-m+1))` (`hOmega_eq_hF`). -/
def hF (q m : ℕ) (t : ℚ) : ℚ :=
  (q : ℚ) ^ (m - 2) * t / ((theta q (m - 2) : ℚ) + (q : ℚ) ^ (m - 2) * t)

/-- `A = ω' θ_(m-1) [X (q-2)/(q-1) + q]` (range (a): `1 ≤ e ≤ q-1`). -/
def hConstA (q m : ℕ) : ℚ :=
  hOm0 q m * (theta q m : ℚ) * ((q : ℚ) ^ m * ((q : ℚ) - 2) / ((q : ℚ) - 1) + (q : ℚ))

/-- `B = [λ D_q + μ P_q - q^2]/q` with `D_q = (X+q+1)(X+q)` and
`P_q = (q-1)(X+q+1) θ_(m-1) + (q+1) θ_m` (range (b): `e = q`). -/
def hConstB (q m : ℕ) : ℚ :=
  (hLam q m * (((q : ℚ) ^ m + (q : ℚ) + 1) * ((q : ℚ) ^ m + (q : ℚ))) +
    hMu q m * (((q : ℚ) - 1) * ((q : ℚ) ^ m + (q : ℚ) + 1) * (theta q m : ℚ) +
      ((q : ℚ) + 1) * (theta q (m + 1) : ℚ)) - (q : ℚ) ^ 2) / (q : ℚ)

/-- `C = 2X + 1 + X(X+1)/(q+1)` (range (c): `e ≥ q+1`). -/
def hConstC (q m : ℕ) : ℚ :=
  2 * (q : ℚ) ^ m + 1 + (q : ℚ) ^ m * ((q : ℚ) ^ m + 1) / ((q : ℚ) + 1)

/-- `C_4 = 2X + 1 + X(X+1)/4` (range (c'): `e ≥ 4`; used for `q = 2`). -/
def hConstC4 (q m : ℕ) : ℚ := 2 * (q : ℚ) ^ m + 1 + (q : ℚ) ^ m * ((q : ℚ) ^ m + 1) / 4

/-- `C_3 = [λ D_3 + μ P_3 - 9]/3` with `D_3 = (X+4)(X+3)`, `P_3 = (2(X+4)+4) θ_(m-1)`
(range (c'): `e = 3`; used for `q = 2`). -/
def hConstC3 (q m : ℕ) : ℚ :=
  (hLam q m * (((q : ℚ) ^ m + 4) * ((q : ℚ) ^ m + 3)) +
    hMu q m * ((2 * ((q : ℚ) ^ m + 4) + 4) * (theta q m : ℚ)) - 9) / 3

/-! ### Basic facts (proved) -/

omit [Fintype K] in
theorem hMem_hyp [Fintype K] {P H : Submodule K V} :
    H ∈ hHyp P ↔ finrank K H + 1 = finrank K V ∧ P ≤ H := by
  simp [hHyp, mem_hyperplanes]

omit [Module.Finite K V] in
theorem hMem_pairs {c : HConfig K V ι m} {P : Submodule K V} {p : ι × ι} :
    p ∈ hPairs c P ↔ p.1 ≠ p.2 ∧ P ≤ c.B p.1 ∧ P ≤ c.B p.2 := by
  simp [hPairs]

omit [Module.Finite K V] in
open Classical in
/-- `hPairs` is the set of off-diagonal pairs of the indices of the blocks through `P`. -/
theorem hPairs_eq_offDiag (c : HConfig K V ι m) (P : Submodule K V) :
    hPairs c P = (Finset.univ.filter (fun i => P ≤ c.B i)).offDiag := by
  ext ⟨i, j⟩
  simp only [hMem_pairs, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

omit [Module.Finite K V] in
open Classical in
/-- `hTau` as the cardinality of a filter. -/
theorem hTau_eq_card (c : HConfig K V ι m) (P H : Submodule K V) :
    hTau c P H = (Finset.univ.filter (fun i => P ≤ c.B i ∧ c.B i ≤ H)).card := by
  rw [hTau, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Module.Finite K V] in
/-- `deg = X + 1 + e`. -/
theorem hDeg_eq (c : HConfig K V ι m) (P : Submodule K V) :
    (deg c.B P : ℤ) = (Fintype.card K : ℤ) ^ m + 1 + hExc c P := by
  unfold hExc
  ring

omit [Fintype K] in
/-- "Two blocks meet in dimension at least `2(2m-2) - (3m-2) = m-2`" (and at most `2m-2`). -/
theorem hInf_finrank_ge [Fintype K] (c : HConfig K V ι m) (i j : ι) :
    m - 2 ≤ finrank K (c.B i ⊓ c.B j : Submodule K V) ∧
      finrank K (c.B i ⊓ c.B j : Submodule K V) ≤ 2 * m - 2 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) (c.B j)
  have h2 := (c.B i ⊔ c.B j).finrank_le
  have h3 := Submodule.finrank_mono (inf_le_left : c.B i ⊓ c.B j ≤ c.B i)
  rw [c.dimB, c.dimB] at h1
  rw [c.dimV] at h2
  rw [c.dimB] at h3
  have := c.hm
  omega

/-- The number of ordered pairs of different indices through `P` is `d (d - 1)`. -/
theorem hPairs_card (c : HConfig K V ι m) (P : Submodule K V) :
    ((hPairs c P).card : ℤ) = (deg c.B P : ℤ) * ((deg c.B P : ℤ) - 1) := by
  classical
  rw [hPairs_eq_offDiag, Finset.offDiag_card, ← deg_eq_card]
  have h : deg c.B P ≤ deg c.B P * deg c.B P := Nat.le_mul_self _
  rw [Nat.cast_sub h]
  push_cast
  ring

/-- `Σ_j p_j(x) = D_e = (X + 1 + e)(X + e)`, in `ℚ`. -/
theorem hPairs_card_rat (c : HConfig K V ι m) (P : Submodule K V) :
    ((hPairs c P).card : ℚ) =
      ((Fintype.card K : ℚ) ^ m + 1 + (hExc c P : ℚ)) * ((Fintype.card K : ℚ) ^ m + (hExc c P : ℚ)) := by
  have h := hPairs_card c P
  rw [hDeg_eq] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  rw [h']
  ring

end CqCover
