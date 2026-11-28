/-
Lemma 2 of `Cq_family_general_m.md` (§2): every hyperplane contains at least q blocks.
This is the only place where the hypothesis (H_m) is used.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Lemma2Aux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- Lemma 2: under (H_m), every hyperplane `H` contains at least `q` blocks. -/
theorem tIn_ge (c : Config K V ι m) (hH : HypothesisH K m) (H : Submodule K V)
    (hdim : finrank K H + 1 = finrank K V) : Fintype.card K ≤ tIn c H := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  by_contra hlt
  set q := Fintype.card K with hq
  -- the blocks inside `H` and the others
  set In := Finset.univ.filter (fun i => c.B i ≤ H) with hIn
  set Out := Finset.univ.filter (fun i => ¬ c.B i ≤ H) with hOut
  have ht : tIn c H = In.card := by
    rw [tIn, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hInOut : In.card + Out.card = Fintype.card ι := by
    rw [hIn, hOut, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  -- in every block a subspace `F i` of codimension 3
  have hF : ∀ i, ∃ F : Submodule K V, F ≤ c.B i ∧ finrank K F + 3 = finrank K (c.B i) :=
    fun i => exists_le_finrank_add_eq (c.B i) 3 (by rw [c.dimB]; omega)
  choose F hFle hFdim using hF
  -- the hyperplanes of the block `i` through `F i`
  let hyp : ι → Finset (Submodule K V) := fun i =>
    Finset.univ.filter (fun X => finrank K X + 1 = finrank K (c.B i) ∧ F i ≤ X ∧ X ≤ c.B i)
  have hypcard : ∀ i, (hyp i).card = q ^ 2 + q + 1 := by
    intro i
    have key := card_hyperplanes_between (hFle i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at key
    have h3 : finrank K (c.B i) - finrank K (F i) = 3 := by have := hFdim i; omega
    rw [h3] at key
    rw [show (hyp i).card = theta (Fintype.card K) 3 from key]
    simp [theta, Finset.sum_range_succ]
    ring
  -- the family: hyperplanes through `F i` of the blocks inside `H`, traces of the others
  set S : Finset (Submodule K V) := In.biUnion hyp ∪ Out.image (fun i => c.B i ⊓ H) with hS
  have hScard : S.card ≤ In.card * (q ^ 2 + q + 1) + Out.card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => (hypcard i).le)
  have hdimH : finrank K H = 3 * (3 + r) - 2 := by have := c.dimV; omega
  have hmemS : ∀ X, X ∈ S ↔ (∃ i, c.B i ≤ H ∧ finrank K X + 1 = finrank K (c.B i) ∧
      F i ≤ X ∧ X ≤ c.B i) ∨ (∃ i, ¬ c.B i ≤ H ∧ c.B i ⊓ H = X) := by
    intro X
    simp [hS, hIn, hOut, hyp]
  have hcn : coveringNumber K (3 * (3 + r) - 2) (2 * (3 + r) - 2) ≤ S.card := by
    refine coveringNumber_le_of_cover_in hdimH S ?_ ?_ ?_
    · intro X hX
      rcases (hmemS X).mp hX with ⟨i, hi, -, -, hXB⟩ | ⟨i, -, rfl⟩
      · exact hXB.trans hi
      · exact inf_le_right
    · intro X hX
      rcases (hmemS X).mp hX with ⟨i, -, hXd, -, -⟩ | ⟨i, hi, rfl⟩
      · have := c.dimB i
        omega
      · have h1 := finrank_inf_hyperplane hdim hi
        have := c.dimB i
        omega
    · intro L hLH hL
      obtain ⟨i, hi⟩ := c.cover L hL
      by_cases hiH : c.B i ≤ H
      · have hY : L ⊔ F i ≤ c.B i := sup_le hi (hFle i)
        have hYd : finrank K (L ⊔ F i : Submodule K V) < finrank K (c.B i) := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq L (F i)
          have h2 := hFdim i
          omega
        obtain ⟨X, hXd, hYX, hXB⟩ := exists_hyperplane_between hY hYd
        exact ⟨X, (hmemS X).mpr (Or.inl ⟨i, hiH, hXd, le_sup_right.trans hYX, hXB⟩),
          le_sup_left.trans hYX⟩
      · exact ⟨c.B i ⊓ H, (hmemS _).mpr (Or.inr ⟨i, hiH, rfl⟩), le_inf hi hLH⟩
  -- the count
  have hcard := c.card
  unfold HypothesisH at hH
  unfold bStar at hcard
  rw [← hq] at hH hcard
  have h1 : In.card + 1 ≤ q := by omega
  have h2 : (In.card + 1) * (q ^ 2 + q) ≤ q * (q ^ 2 + q) := Nat.mul_le_mul_right _ h1
  nlinarith [h2, hScard, hcn, hH, hcard, hInOut]

/-- Lemma 2 in the form used later: `u_H ≥ 0`. -/
theorem uOf_nonneg (c : Config K V ι m) (hH : HypothesisH K m) (H : Submodule K V)
    (hdim : finrank K H + 1 = finrank K V) : 0 ≤ uOf c H := by
  have := tIn_ge c hH H hdim
  unfold uOf
  omega

end CqCover

#print axioms CqCover.tIn_ge
#print axioms CqCover.uOf_nonneg
