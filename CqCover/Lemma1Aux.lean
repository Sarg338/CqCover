/-
Auxiliary lemmas for Lemma 1 of `Cq_family_general_m.md` (§1, Degrees).

  * `light_comb`: the purely combinatorial equality argument of Lemma 1 (double count of
    incidences, double count of ordered pairs, equality case);
  * `linesThrough`, `card_linesThrough`, `card_linesThrough_le`: the finite set of lines through a
    point, and the number of them inside a subspace through the point;
  * `finrank_point_sup_span`: a point and a vector outside it span a line;
  * `deg_eq_card`: `deg` as the cardinality of a `Finset.filter`.
-/
import Mathlib
import CqCover.Setup

open Module Finset

namespace CqCover

/-! ### The combinatorial core -/

section Comb

variable {α ι : Type*}

open Classical in
/-- The equality argument of Lemma 1, for an abstract incidence relation `r i L` ("the line `L`
lies in the block `i`") between a finite set `I` of `Q + 1` blocks and a finite set `𝓛` of lines.
If every line lies in a block, every block contains `N` lines, any two blocks with different
indices share at least `t` lines, and `|𝓛| + Q t = (Q + 1) N`, then any two blocks with different
indices share exactly `t` lines, and a line in two blocks with different indices lies in all
blocks.  (No distinctness of the blocks is assumed: `i ≠ j` is about indices.) -/
theorem light_comb (𝓛 : Finset α) (I : Finset ι) (r : ι → α → Prop) (Q t N : ℕ)
    (hI : I.card = Q + 1)
    (hcov : ∀ L ∈ 𝓛, ∃ i ∈ I, r i L)
    (hN : ∀ i ∈ I, (𝓛.filter (fun L => r i L)).card = N)
    (hcard : 𝓛.card + Q * t = (Q + 1) * N)
    (ht : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → t ≤ (𝓛.filter (fun L => r i L ∧ r j L)).card) :
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (𝓛.filter (fun L => r i L ∧ r j L)).card = t) ∧
      (∀ L ∈ 𝓛, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i L → r j L → ∀ k ∈ I, r k L) := by
  -- `μ L`: the number of blocks containing the line `L`
  set μ : α → ℕ := fun L => (I.filter (fun i => r i L)).card with hμ
  have hμ1 : ∀ L ∈ 𝓛, 1 ≤ μ L := by
    intro L hL
    obtain ⟨i, hi, hr⟩ := hcov L hL
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hr⟩⟩
  have hμle : ∀ L, μ L ≤ Q + 1 := fun L => hI ▸ Finset.card_filter_le _ _
  -- (i) Σ μ = (Q+1) N, hence Σ (μ - 1) = Q t
  have h1 : ∑ L ∈ 𝓛, μ L = (Q + 1) * N := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := 𝓛) (t := I) (r := fun L i => r i L)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [hμ, h, Finset.sum_congr rfl hN, Finset.sum_const, hI, smul_eq_mul]
  have h1' : ∑ L ∈ 𝓛, (μ L - 1) = Q * t := by
    have h : ∑ L ∈ 𝓛, μ L = ∑ L ∈ 𝓛, (μ L - 1) + 𝓛.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun L hL => by have := hμ1 L hL; omega
    omega
  -- (ii) ordered pairs of different blocks through a line
  have h2 : ∑ L ∈ 𝓛, μ L * (μ L - 1) =
      ∑ p ∈ I.offDiag, (𝓛.filter (fun L => r p.1 L ∧ r p.2 L)).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := 𝓛) (t := I.offDiag) (r := fun L (p : ι × ι) => r p.1 L ∧ r p.2 L)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [← h]
    refine Finset.sum_congr rfl fun L _ => ?_
    have e : I.offDiag.filter (fun p : ι × ι => r p.1 L ∧ r p.2 L) =
        (I.filter (fun i => r i L)).offDiag := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [e, Finset.offDiag_card, Nat.mul_sub_one]
  have hconst : ∑ _p ∈ I.offDiag, t = (Q + 1) * Q * t := by
    rw [Finset.sum_const, Finset.offDiag_card, hI, smul_eq_mul]
    congr 1
    rw [Nat.mul_succ (Q + 1) Q]
    omega
  have hle3 : ∀ p ∈ I.offDiag, t ≤ (𝓛.filter (fun L => r p.1 L ∧ r p.2 L)).card := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact ht p.1 hp.1 p.2 hp.2.1 hp.2.2
  have h3 : (Q + 1) * Q * t ≤
      ∑ p ∈ I.offDiag, (𝓛.filter (fun L => r p.1 L ∧ r p.2 L)).card := by
    rw [← hconst]
    exact Finset.sum_le_sum hle3
  -- (iii) μ (μ - 1) ≤ (Q+1) (μ - 1)
  have hle4 : ∀ L ∈ 𝓛, μ L * (μ L - 1) ≤ (Q + 1) * (μ L - 1) :=
    fun L _ => Nat.mul_le_mul_right _ (hμle L)
  have hsum4 : ∑ L ∈ 𝓛, (Q + 1) * (μ L - 1) = (Q + 1) * Q * t := by
    rw [← Finset.mul_sum, h1', mul_assoc]
  have h4 : ∑ L ∈ 𝓛, μ L * (μ L - 1) ≤ (Q + 1) * Q * t := by
    rw [← hsum4]
    exact Finset.sum_le_sum hle4
  -- (iv) equality everywhere
  have e3 : ∑ _p ∈ I.offDiag, t =
      ∑ p ∈ I.offDiag, (𝓛.filter (fun L => r p.1 L ∧ r p.2 L)).card := by
    rw [hconst]
    exact le_antisymm h3 (h2 ▸ h4)
  have e4 : ∑ L ∈ 𝓛, μ L * (μ L - 1) = ∑ L ∈ 𝓛, (Q + 1) * (μ L - 1) := by
    rw [hsum4]
    exact le_antisymm h4 (h2 ▸ h3)
  have E3 := (Finset.sum_eq_sum_iff_of_le hle3).mp e3
  have E4 := (Finset.sum_eq_sum_iff_of_le hle4).mp e4
  refine ⟨fun i hi j hj hij => (E3 (i, j) (Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)).symm, ?_⟩
  intro L hL i hi j hj hij hri hrj
  have h2le : 1 < μ L :=
    Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hri⟩, j, Finset.mem_filter.mpr ⟨hj, hrj⟩,
      hij⟩
  have hfull : μ L = I.card := by
    have h := E4 L hL
    have hpos : 0 < μ L - 1 := by omega
    rw [hI]
    exact Nat.eq_of_mul_eq_mul_right hpos h
  exact Finset.card_filter_eq_iff.mp hfull
end Comb

/-! ### Lines through a point -/

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι]

open Classical in
/-- The finite set of lines (2-dimensional subspaces) through `P`. -/
noncomputable def linesThrough [Fintype (Submodule K V)] (P : Submodule K V) :
    Finset (Submodule K V) :=
  univ.filter (fun L => finrank K L = 2 ∧ P ≤ L)

omit [Fintype K] [Module.Finite K V] in
theorem mem_linesThrough [Fintype (Submodule K V)] {P L : Submodule K V} :
    L ∈ linesThrough P ↔ finrank K L = 2 ∧ P ≤ L := by
  simp [linesThrough]

open Classical in
/-- A `j`-dimensional subspace `W` through the point `P` contains `theta q (j - 1)` lines
through `P`. -/
theorem card_linesThrough_le [Fintype (Submodule K V)] {P W : Submodule K V}
    (hP : finrank K P = 1) (h : P ≤ W) :
    ((linesThrough P).filter (fun L => L ≤ W)).card =
      theta (Fintype.card K) (finrank K W - 1) := by
  have key := card_covers_between h
  rw [hP] at key
  rw [← key, Nat.card_eq_fintype_card, Fintype.card_subtype, linesThrough, Finset.filter_filter]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- The number of lines through a point. -/
theorem card_linesThrough [Fintype (Submodule K V)] {P : Submodule K V} (hP : finrank K P = 1) :
    (linesThrough P).card = theta (Fintype.card K) (finrank K V - 1) := by
  classical
  have h := card_linesThrough_le hP (le_top : P ≤ ⊤)
  rw [finrank_top] at h
  rw [← h]
  congr 1
  exact (Finset.filter_true_of_mem fun L _ => le_top).symm

omit [Fintype K] in
/-- A point and a vector outside it span a line. -/
theorem finrank_point_sup_span {P : Submodule K V} (hP : finrank K P = 1) {v : V} (hv : v ∉ P) :
    finrank K (P ⊔ K ∙ v : Submodule K V) = 2 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ P.zero_mem)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ v)
  rw [hP, finrank_span_singleton hv0] at h1
  have h2 : finrank K (P ⊓ K ∙ v : Submodule K V) ≠ 1 := by
    intro h
    have e : P ⊓ K ∙ v = K ∙ v :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h, finrank_span_singleton hv0])
    exact hv ((inf_eq_right.mp e) (Submodule.mem_span_singleton_self v))
  have h3 : finrank K (P ⊓ K ∙ v : Submodule K V) ≤ 1 := by
    have := Submodule.finrank_mono (inf_le_left : P ⊓ K ∙ v ≤ P)
    omega
  omega

omit [Fintype K] [Module.Finite K V] in
open Classical in
/-- `deg` as the cardinality of a filter. -/
theorem deg_eq_card (B : ι → Submodule K V) (P : Submodule K V) :
    deg B P = (univ.filter (fun i => P ≤ B i)).card := by
  rw [deg, Nat.card_eq_fintype_card, Fintype.card_subtype]

end CqCover
