/-
Lemma 1 of `Cq_family_general_m.md` (§1, Degrees).

  deg(x) ≥ q^m + 1 for every point x.  If deg(x) = q^m + 1, there is an (m-1)-space Z(x) through x
  such that any two of the blocks through x meet exactly in Z(x).

"Any two of the blocks" means two different indices here (the blocks are an indexed family).
-/
import Mathlib
import CqCover.Setup
import CqCover.Lemma1Aux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- Lemma 1, first part: every point lies in at least `q^m + 1` blocks. -/
theorem deg_ge (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    Fintype.card K ^ m + 1 ≤ deg c.B P := by
  classical
  have hfin := finite_submodule K V
  let _ := Fintype.ofFinite (Submodule K V)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [deg_eq_card]
  set q := Fintype.card K with hq
  set I := Finset.univ.filter (fun i => P ≤ c.B i) with hIdef
  set 𝓛 := linesThrough P with h𝓛
  -- double count of the pairs (block through P, line through P inside it)
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝓛) (t := I) (r := fun L i => L ≤ c.B i)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  have hN : ∀ i ∈ I, (𝓛.filter (fun L => L ≤ c.B i)).card = theta q (2 * (3 + r) - 2) := by
    intro i hi
    rw [card_linesThrough_le hP (Finset.mem_filter.mp hi).2, c.dimB]
    congr 1
  have hL : 𝓛.card = theta q (3 * (3 + r) - 2) := by
    rw [card_linesThrough hP, c.dimV]
    congr 1
  have h1 : 𝓛.card ≤ ∑ L ∈ 𝓛, (I.filter (fun i => L ≤ c.B i)).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun L hL => ?_
    obtain ⟨hL2, hPL⟩ := mem_linesThrough.mp hL
    obtain ⟨i, hi⟩ := c.cover L hL2
    exact Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPL.trans hi⟩, hi⟩⟩
  rw [hdc, Finset.sum_congr rfl hN, Finset.sum_const, smul_eq_mul, hL] at h1
  have h2 := theta_add q (3 + r) (2 * (3 + r) - 2)
  rw [show 3 + r + (2 * (3 + r) - 2) = 3 * (3 + r) - 2 by omega] at h2
  have h3 : 0 < theta q (3 + r) := theta_pos (by omega)
  by_contra hlt
  have h4 : I.card ≤ q ^ (3 + r) := by omega
  have h5 := Nat.mul_le_mul_right (theta q (2 * (3 + r) - 2)) h4
  omega

/-- Lemma 1, second part: at a point of degree exactly `q^m + 1` any two different blocks through
the point meet exactly in one and the same `(m-1)`-dimensional subspace `Z` through the point. -/
theorem light_point (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hdeg : deg c.B P = Fintype.card K ^ m + 1) :
    ∃ Z : Submodule K V, finrank K Z = m - 1 ∧ P ≤ Z ∧
      ∀ i j : ι, i ≠ j → P ≤ c.B i → P ≤ c.B j → c.B i ⊓ c.B j = Z := by
  classical
  have hfin := finite_submodule K V
  let _ := Fintype.ofFinite (Submodule K V)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [deg_eq_card] at hdeg
  set q := Fintype.card K with hq
  have hq0 : 0 < q := Fintype.card_pos
  set I := Finset.univ.filter (fun i => P ≤ c.B i) with hIdef
  set 𝓛 := linesThrough P with h𝓛
  have memI : ∀ i, i ∈ I ↔ P ≤ c.B i := fun i => by simp [hIdef]
  -- two blocks meet in dimension at least `m - 1`
  have dim_inf : ∀ i j, 2 + r ≤ finrank K (c.B i ⊓ c.B j : Submodule K V) := by
    intro i j
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) (c.B j)
    have h2 := (c.B i ⊔ c.B j).finrank_le
    rw [c.dimB, c.dimB] at h1
    rw [c.dimV] at h2
    omega
  -- the lines through `P` shared by two blocks through `P`
  have hpair : ∀ i ∈ I, ∀ j ∈ I, (𝓛.filter (fun L => L ≤ c.B i ∧ L ≤ c.B j)).card =
      theta q (finrank K (c.B i ⊓ c.B j : Submodule K V) - 1) := by
    intro i hi j hj
    simp only [← le_inf_iff]
    exact card_linesThrough_le hP (le_inf ((memI i).mp hi) ((memI j).mp hj))
  have hcomb := light_comb 𝓛 I (fun i L => L ≤ c.B i) (q ^ (3 + r)) (theta q (1 + r))
    (theta q (4 + 2 * r)) hdeg
    (by
      intro L hL
      obtain ⟨hL2, hPL⟩ := mem_linesThrough.mp hL
      obtain ⟨i, hi⟩ := c.cover L hL2
      exact ⟨i, (memI i).mpr (hPL.trans hi), hi⟩)
    (by
      intro i hi
      rw [card_linesThrough_le hP ((memI i).mp hi), c.dimB]
      congr 1
      omega)
    (by
      rw [card_linesThrough hP, c.dimV]
      have h1 := theta_add q (3 + r) (4 + 2 * r)
      have h2 := theta_add q (3 + r) (1 + r)
      rw [show 3 + r + (4 + 2 * r) = 3 * (3 + r) - 1 - 1 by omega] at h1
      rw [show 3 + r + (1 + r) = 4 + 2 * r by omega] at h2
      rw [h1, h2]
      ring)
    (by
      intro i hi j hj _
      rw [hpair i hi j hj]
      exact theta_mono q (by have := dim_inf i j; omega))
  obtain ⟨hA, hB⟩ := hcomb
  -- two different blocks through `P` meet in dimension exactly `m - 1`
  have hdim : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → finrank K (c.B i ⊓ c.B j : Submodule K V) = 2 + r := by
    intro i hi j hj hij
    have h := hA i hi j hj hij
    rw [hpair i hi j hj] at h
    have h2 := dim_inf i j
    by_contra hne
    have h3 : 1 + r < finrank K (c.B i ⊓ c.B j : Submodule K V) - 1 := by omega
    exact (theta_strictMono hq0 h3).ne' h
  obtain ⟨i0, hi0, j0, hj0, hij0⟩ := Finset.one_lt_card.mp
    (by rw [hdeg]; have := pow_pos hq0 (3 + r); omega : 1 < I.card)
  refine ⟨c.B i0 ⊓ c.B j0, ?_, le_inf ((memI i0).mp hi0) ((memI j0).mp hj0), ?_⟩
  · rw [hdim i0 hi0 j0 hj0 hij0]
    omega
  · intro i j hij hPi hPj
    have hi := (memI i).mpr hPi
    have hj := (memI j).mpr hPj
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro v hv
      by_cases hvP : v ∈ P
      · exact ⟨hPi hvP, hPj hvP⟩
      · have hL2 := finrank_point_sup_span hP hvP
        have hLmem : (P ⊔ K ∙ v : Submodule K V) ∈ 𝓛 :=
          mem_linesThrough.mpr ⟨hL2, le_sup_left⟩
        have hLZ : (P ⊔ K ∙ v : Submodule K V) ≤ c.B i0 ⊓ c.B j0 :=
          sup_le (le_inf ((memI i0).mp hi0) ((memI j0).mp hj0))
            ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
        have hall := hB _ hLmem i0 hi0 j0 hj0 hij0 (hLZ.trans inf_le_left) (hLZ.trans inf_le_right)
        have hv' : v ∈ (P ⊔ K ∙ v : Submodule K V) :=
          (le_sup_right : K ∙ v ≤ P ⊔ K ∙ v) (Submodule.mem_span_singleton_self v)
        exact ⟨hall i hi hv', hall j hj hv'⟩
    · rw [hdim i0 hi0 j0 hj0 hij0, hdim i hi j hj hij]

end CqCover

#print axioms CqCover.deg_ge
#print axioms CqCover.light_point
