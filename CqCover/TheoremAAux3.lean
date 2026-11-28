/-
The local lemmas of Part A of `C2_8_5_2_equals_79.md`: Lemmas A1, A2, A3 and the local bound (2).

Setting: `|K| = 2`, `dim V = 7`, `D` a finite set of 4-dimensional subspaces (blocks) such that
every 2-dimensional subspace lies in a block.  For a point `x` (`finrank K x = 1`):

  note                      here
  deg(x)                    `(ta_thr D x).card`
  lines L through x         `L ∈ ta_up x`
  μ(L)                      `(ta_thr D L).card`
  p(x)                      `(ta_pairs (ta_thr D x) 2).card`
  s(x)                      `(ta_pairs (ta_thr D x) 3).card`

The local bound (2), `p/3 + 3s/7 - e^2/2 ≤ (370/21) e` with `e = deg - 9`, is stated after
multiplying by 42 and substituting `e = d - 9`, in natural numbers:
`14 p + 18 s + 4959 ≤ 21 d (d - 1) + 383 d`.
-/
import Mathlib
import CqCover.TheoremAAux2

open Module Finset

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V]

/-- Every line through a point lies in a block: `μ ≥ 1`. -/
theorem ta_mu_pos {D : Finset (Submodule K V)}
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x L : Submodule K V}
    (hx : finrank K x = 1) (hL : L ∈ ta_up x) : 1 ≤ (ta_thr D L).card := by
  obtain ⟨hL2, -⟩ := ta_mem_up.mp hL
  obtain ⟨B, hB, hLB⟩ := hcov L (by omega)
  exact Finset.card_pos.mpr ⟨B, ta_mem_thr.mpr ⟨hB, hLB⟩⟩

/-- Lemma A1(a): `Σ_L (μ(L) - 1) = 7 deg(x) - 63` over the 63 lines through `x`. -/
theorem ta_A1a (hq : Fintype.card K = 2) (hV : finrank K V = 7) {D : Finset (Submodule K V)}
    (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) :
    ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) + 63 = 7 * (ta_thr D x).card := by
  obtain ⟨-, -, -, t3, -, -, t6, -⟩ := ta_theta_two
  have h1 := ta_star_sum D hdim x
  rw [hq, hx, show 4 - 1 = 3 from rfl, t3] at h1
  have h2 := ta_sum_sub_one (ta_up x) (fun L => (ta_thr D L).card)
    (fun L hL => ta_mu_pos hcov hx hL)
  have h3 := ta_card_up x
  rw [hq, hx, hV, show 7 - 1 = 6 from rfl, t6] at h3
  omega

/-- Lemma A1(a), consequence: `deg(x) ≥ 9`. -/
theorem ta_deg_ge (hq : Fintype.card K = 2) (hV : finrank K V = 7) {D : Finset (Submodule K V)}
    (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) : 9 ≤ (ta_thr D x).card := by
  have h := ta_A1a hq hV hdim hcov hx
  omega

/-- Lemma A1(b): `Σ_L μ(L) (μ(L) - 1) = p(x) + 3 s(x)`. -/
theorem ta_A1b (hq : Fintype.card K = 2) (hV : finrank K V = 7) {D : Finset (Submodule K V)}
    (hdim : ∀ B ∈ D, finrank K B = 4) {x : Submodule K V} (hx : finrank K x = 1) :
    ∑ L ∈ ta_up x, (ta_thr D L).card * ((ta_thr D L).card - 1) =
      (ta_pairs (ta_thr D x) 2).card + 3 * (ta_pairs (ta_thr D x) 3).card := by
  classical
  obtain ⟨t0, t1, t2, -, -, -, -, -⟩ := ta_theta_two
  have hS : ∀ B ∈ ta_thr D x, finrank K B = 4 := fun B hB => hdim B (ta_mem_thr.mp hB).1
  have h : ∑ p ∈ (ta_thr D x).offDiag, theta 2 (finrank K (p.1 ⊓ p.2 : Submodule K V) - 1) =
      theta 2 0 * (ta_pairs (ta_thr D x) 1).card + theta 2 1 * (ta_pairs (ta_thr D x) 2).card +
        theta 2 2 * (ta_pairs (ta_thr D x) 3).card :=
    ta_sum_pairs hV (ta_thr D x) hS (fun k => theta 2 (k - 1))
  rw [ta_star_pairs D x, hq, hx, h, t0, t1, t2]
  ring

/-- Lemma A1(c): if `deg(x) = 9` then `p(x) = s(x) = 0`. -/
theorem ta_A1c (hq : Fintype.card K = 2) (hV : finrank K V = 7) {D : Finset (Submodule K V)}
    (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) (hd : (ta_thr D x).card = 9) :
    (ta_pairs (ta_thr D x) 2).card = 0 ∧ (ta_pairs (ta_thr D x) 3).card = 0 := by
  have ha := ta_A1a hq hV hdim hcov hx
  rw [hd] at ha
  have h0 : ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) = 0 := by omega
  have hb := ta_A1b hq hV hdim hx
  have hz : ∑ L ∈ ta_up x, (ta_thr D L).card * ((ta_thr D L).card - 1) = 0 := by
    refine Finset.sum_eq_zero fun L hL => ?_
    rw [Finset.sum_eq_zero_iff.mp h0 L hL, mul_zero]
  omega

/-- Lemma A2, first part: if `deg(x) = 10`, every line through `x` has `μ ≤ 7`.

The note argues in `V/x` with the points `Z + Y`; here the same argument is run with vectors:
if `L_0 = x + <y>` had `μ = 8` and `W_9`, `W_10` were the two blocks through `x` not containing
`L_0`, then `z + y ∈ W_10` for every `z ∈ W_9` outside `x`, and for `z_1, z_2 ∈ W_9` independent
modulo `x` this gives `y = (z_1 + y) + (z_2 + y) - (z_1 + z_2 + y) ∈ W_10`. -/
theorem ta_A2_mu_le (hq : Fintype.card K = 2) (hV : finrank K V = 7)
    {D : Finset (Submodule K V)} (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) (hd : (ta_thr D x).card = 10) :
    ∀ L ∈ ta_up x, (ta_thr D L).card ≤ 7 := by
  classical
  intro L0 hL0
  by_contra hcon
  have hsum := ta_A1a hq hV hdim hcov hx
  rw [hd] at hsum
  have hsum7 : ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) = 7 := by omega
  obtain ⟨hL0c, hother⟩ := ta_sum_dominant (ta_up x) (fun L => (ta_thr D L).card - 1) 7 hsum7
    hL0 (by show 7 ≤ (ta_thr D L0).card - 1; omega)
  have hL0c' : (ta_thr D L0).card = 8 := by
    have : (ta_thr D L0).card - 1 = 7 := hL0c
    omega
  obtain ⟨hL02, hxL0⟩ := ta_mem_up.mp hL0
  -- the two blocks through `x` that do not contain `L0`
  have hsplit := Finset.card_filter_add_card_filter_not (s := ta_thr D x)
    (fun B => L0 ≤ B)
  rw [← ta_thr_eq_filter D hxL0, hL0c', hd] at hsplit
  have h2 : ((ta_thr D x).filter (fun B => ¬ L0 ≤ B)).card = 2 := by omega
  obtain ⟨W9, W10, -, hW⟩ := Finset.card_eq_two.mp h2
  have hmem : ∀ B, B ∈ D → x ≤ B → ¬ L0 ≤ B → B = W9 ∨ B = W10 := by
    intro B hB hxB hLB
    have h : B ∈ (ta_thr D x).filter (fun B => ¬ L0 ≤ B) :=
      Finset.mem_filter.mpr ⟨ta_mem_thr.mpr ⟨hB, hxB⟩, hLB⟩
    rw [hW] at h
    simpa using h
  have hW9 : W9 ∈ (ta_thr D x).filter (fun B => ¬ L0 ≤ B) := by rw [hW]; simp
  have hW10 : W10 ∈ (ta_thr D x).filter (fun B => ¬ L0 ≤ B) := by rw [hW]; simp
  obtain ⟨hW9x, hW9L⟩ := Finset.mem_filter.mp hW9
  obtain ⟨hW9D, hxW9⟩ := ta_mem_thr.mp hW9x
  obtain ⟨hW10x, hW10L⟩ := Finset.mem_filter.mp hW10
  obtain ⟨-, hxW10⟩ := ta_mem_thr.mp hW10x
  -- `L0 = x + <y>`
  obtain ⟨y, hyL, hyx⟩ := ta_exists_notMem (U := x) (W := L0) (by omega)
  have hL0eq : x ⊔ K ∙ y = L0 := ta_sup_span_eq hxL0 hL02 hyL hyx
  have hy_notin : ∀ B : Submodule K V, x ≤ B → ¬ L0 ≤ B → y ∉ B := by
    intro B hxB hLB hyB
    exact hLB (hL0eq ▸ sup_le hxB ((Submodule.span_singleton_le_iff_mem y B).mpr hyB))
  -- the key claim: `z + y ∈ W10` for every `z ∈ W9` outside `x`
  have key : ∀ z ∈ W9, z ∉ x → z + y ∈ W10 := by
    intro z hz hzx
    have hzy : z + y ∉ x := fun h => hy_notin W9 hxW9 hW9L (by
      have h' := W9.sub_mem (hxW9 h) hz
      simpa using h')
    obtain ⟨B, hB, hle⟩ := hcov _ (finrank_point_sup_span hx hzy)
    have hxB : x ≤ B := le_sup_left.trans hle
    have hzyB : z + y ∈ B :=
      hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    by_cases hLB : L0 ≤ B
    · exfalso
      have hyB : y ∈ B := hLB hyL
      have hzB : z ∈ B := by
        have h' := B.sub_mem hzyB hyB
        simpa using h'
      have hZ2 := finrank_point_sup_span hx hzx
      have hZup : x ⊔ K ∙ z ∈ ta_up x := ta_mem_up.mpr ⟨by rw [hZ2, hx], le_sup_left⟩
      have hZW9 : x ⊔ K ∙ z ≤ W9 :=
        sup_le hxW9 ((Submodule.span_singleton_le_iff_mem z W9).mpr hz)
      have hZB : x ⊔ K ∙ z ≤ B :=
        sup_le hxB ((Submodule.span_singleton_le_iff_mem z B).mpr hzB)
      have hZne : x ⊔ K ∙ z ≠ L0 := fun h => hW9L (h ▸ hZW9)
      have hmu : (ta_thr D (x ⊔ K ∙ z)).card - 1 = 0 := hother _ hZup hZne
      have hBW9 : B ≠ W9 := fun h => hW9L (h ▸ hLB)
      have h1 : 1 < (ta_thr D (x ⊔ K ∙ z)).card :=
        Finset.one_lt_card.mpr ⟨B, ta_mem_thr.mpr ⟨hB, hZB⟩, W9, ta_mem_thr.mpr ⟨hW9D, hZW9⟩,
          hBW9⟩
      omega
    · rcases hmem B hB hxB hLB with h | h
      · rw [h] at hzyB
        exact absurd (by have h' := W9.sub_mem hzyB hz; simpa using h')
          (hy_notin W9 hxW9 hW9L)
      · rw [h] at hzyB
        exact hzyB
  -- two vectors of `W9` independent modulo `x`
  have hW9dim := hdim W9 hW9D
  obtain ⟨z1, hz1, hz1x⟩ := ta_exists_notMem (U := x) (W := W9) (by omega)
  have hZ1 := finrank_point_sup_span hx hz1x
  obtain ⟨z2, hz2, hz2x⟩ := ta_exists_notMem (U := x ⊔ K ∙ z1) (W := W9) (by omega)
  have hz2x' : z2 ∉ x := fun h => hz2x (Submodule.mem_sup_left h)
  have hz12 : z1 + z2 ∉ x := fun h => hz2x (by
    have h' := (x ⊔ K ∙ z1).sub_mem (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z1))
    simpa using h')
  have a1 := key z1 hz1 hz1x
  have a2 := key z2 hz2 hz2x'
  have a3 := key (z1 + z2) (W9.add_mem hz1 hz2) hz12
  have hyW10 : y ∈ W10 := by
    have h' := W10.sub_mem (W10.add_mem a1 a2) a3
    have e : z1 + y + (z2 + y) - (z1 + z2 + y) = y := by abel
    rwa [e] at h'
  exact hy_notin W10 hxW10 hW10L hyW10

/-- Lemma A2: if `deg(x) = 10` then `p(x) + 3 s(x) ≤ 49`. -/
theorem ta_A2 (hq : Fintype.card K = 2) (hV : finrank K V = 7) {D : Finset (Submodule K V)}
    (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) (hd : (ta_thr D x).card = 10) :
    (ta_pairs (ta_thr D x) 2).card + 3 * (ta_pairs (ta_thr D x) 3).card ≤ 49 := by
  rw [← ta_A1b hq hV hdim hx]
  have hmu := ta_A2_mu_le hq hV hdim hcov hx hd
  have hsum := ta_A1a hq hV hdim hcov hx
  rw [hd] at hsum
  calc ∑ L ∈ ta_up x, (ta_thr D L).card * ((ta_thr D L).card - 1)
      ≤ ∑ L ∈ ta_up x, 7 * ((ta_thr D L).card - 1) :=
        Finset.sum_le_sum fun L hL => Nat.mul_le_mul_right _ (hmu L hL)
    _ = 7 * ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) := by rw [Finset.mul_sum]
    _ ≤ 49 := by omega

/-- Lemma A3, Case 1: if `deg(x) = 11` and a line `Y` through `x` lies in all eleven blocks
through `x`, then no two of them meet in dimension 1, and at most 6 ordered pairs meet in
dimension 3 (`u ≤ 3` in the note).

The note's `(V/x)/Y` is replaced by the 31 planes through `Y`: each of the eleven blocks contains
3 of them, each plane lies in a block, and two blocks meeting in dimension 3 share exactly one. -/
theorem ta_A3_case1 (hq : Fintype.card K = 2) (hV : finrank K V = 7)
    {D : Finset (Submodule K V)} (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) (hd : (ta_thr D x).card = 11) {Y : Submodule K V}
    (hY : Y ∈ ta_up x) (hall : ∀ B ∈ ta_thr D x, Y ≤ B) :
    (ta_pairs (ta_thr D x) 1).card = 0 ∧ (ta_pairs (ta_thr D x) 3).card ≤ 6 := by
  classical
  obtain ⟨t0, t1, t2, -, -, t5, -, -⟩ := ta_theta_two
  obtain ⟨hY2, hxY⟩ := ta_mem_up.mp hY
  have hY2' : finrank K Y = 2 := by omega
  have hSeq : ta_thr D Y = ta_thr D x :=
    Finset.Subset.antisymm (ta_thr_subset D hxY)
      (fun B hB => ta_mem_thr.mpr ⟨(ta_mem_thr.mp hB).1, hall B hB⟩)
  have hS : ∀ B ∈ ta_thr D x, finrank K B = 4 := fun B hB => hdim B (ta_mem_thr.mp hB).1
  constructor
  · rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨h1, h2, -, h3⟩ := ta_mem_pairs.mp hp
    have h4 := Submodule.finrank_mono (le_inf (hall _ h1) (hall _ h2))
    omega
  · -- the planes through `Y`
    have hsum := ta_star_sum D hdim Y
    rw [hSeq, hd, hq, hY2', show 4 - 2 = 2 from rfl, t2] at hsum
    have hcard := ta_card_up Y
    rw [hq, hV, hY2', show 7 - 2 = 5 from rfl, t5] at hcard
    have hpos : ∀ Q ∈ ta_up Y, 1 ≤ (ta_thr D Q).card := by
      intro Q hQ
      obtain ⟨hQ3, hYQ⟩ := ta_mem_up.mp hQ
      obtain ⟨v, hvQ, hvY⟩ := ta_exists_notMem (U := Y) (W := Q) (by omega)
      have hvx : v ∉ x := fun h => hvY (hxY h)
      obtain ⟨B, hB, hle⟩ := hcov _ (finrank_point_sup_span hx hvx)
      have hxB : x ≤ B := le_sup_left.trans hle
      have hvB : v ∈ B := hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      have hYB : Y ≤ B := hall B (ta_mem_thr.mpr ⟨hB, hxB⟩)
      have hQeq : Y ⊔ K ∙ v = Q := ta_sup_span_eq hYQ hQ3 hvQ hvY
      exact Finset.card_pos.mpr ⟨B, ta_mem_thr.mpr
        ⟨hB, hQeq ▸ sup_le hYB ((Submodule.span_singleton_le_iff_mem v B).mpr hvB)⟩⟩
    have hsub := ta_sum_sub_one (ta_up Y) (fun Q => (ta_thr D Q).card) hpos
    have h2 : ∑ Q ∈ ta_up Y, ((ta_thr D Q).card - 1) = 2 := by
      omega
    have hle2 : ∀ Q ∈ ta_up Y, (ta_thr D Q).card - 1 ≤ 2 := by
      intro Q hQ
      have h := Finset.single_le_sum (f := fun Q => (ta_thr D Q).card - 1)
        (fun _ _ => Nat.zero_le _) hQ
      exact le_trans h (le_of_eq h2)
    have hpairs := ta_star_pairs D Y
    have hcls : ∑ p ∈ (ta_thr D x).offDiag,
        theta 2 (finrank K (p.1 ⊓ p.2 : Submodule K V) - 2) =
        theta 2 0 * (ta_pairs (ta_thr D x) 1).card + theta 2 0 * (ta_pairs (ta_thr D x) 2).card +
          theta 2 1 * (ta_pairs (ta_thr D x) 3).card :=
      ta_sum_pairs hV (ta_thr D x) hS (fun k => theta 2 (k - 2))
    rw [hSeq, hq, hY2', hcls, t0, t1] at hpairs
    calc (ta_pairs (ta_thr D x) 3).card
        = ∑ Q ∈ ta_up Y, (ta_thr D Q).card * ((ta_thr D Q).card - 1) := by omega
      _ ≤ ∑ Q ∈ ta_up Y, 3 * ((ta_thr D Q).card - 1) :=
        Finset.sum_le_sum fun Q hQ => Nat.mul_le_mul_right _ (by have := hle2 Q hQ; omega)
      _ = 3 * 2 := by rw [← Finset.mul_sum, h2]
      _ = 6 := rfl

/-- Lemma A3: if `deg(x) = 11` then `7 p(x) + 9 s(x) ≤ 782`. -/
theorem ta_A3 (hq : Fintype.card K = 2) (hV : finrank K V = 7) {D : Finset (Submodule K V)}
    (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) (hd : (ta_thr D x).card = 11) :
    7 * (ta_pairs (ta_thr D x) 2).card + 9 * (ta_pairs (ta_thr D x) 3).card ≤ 782 := by
  classical
  have hS : ∀ B ∈ ta_thr D x, finrank K B = 4 := fun B hB => hdim B (ta_mem_thr.mp hB).1
  have hcp := ta_card_pairs hV (ta_thr D x) hS
  rw [hd] at hcp
  by_cases h : ∃ Y ∈ ta_up x, 11 ≤ (ta_thr D Y).card
  · -- Case 1: a line through `x` in all eleven blocks
    obtain ⟨Y, hY, h11⟩ := h
    have hsub := ta_thr_subset D (ta_mem_up.mp hY).2
    have heq : ta_thr D Y = ta_thr D x := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨h1, h3⟩ := ta_A3_case1 hq hV hdim hcov hx hd hY
      (fun B hB => (ta_mem_thr.mp (show B ∈ ta_thr D Y by rw [heq]; exact hB)).2)
    omega
  · -- Case 2: `μ ≤ 10` on every line through `x`
    push Not at h
    have hb := ta_A1b hq hV hdim hx
    have ha := ta_A1a hq hV hdim hcov hx
    rw [hd] at ha
    have hconv := ta_convex (ta_up x) (fun L => (ta_thr D L).card - 1)
      (fun L hL => by have := h L hL; show (ta_thr D L).card - 1 ≤ 9; omega)
      (by show ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) = 14; omega)
    have hle : ∑ L ∈ ta_up x, (ta_thr D L).card * ((ta_thr D L).card - 1) ≤
        ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) * ((ta_thr D L).card - 1 + 1) :=
      Finset.sum_le_sum fun L hL => by
        have h1 : 1 ≤ (ta_thr D L).card := ta_mu_pos hcov hx hL
        exact le_of_eq (by rw [Nat.sub_add_cancel h1, mul_comm])
    have hconv' : ∑ L ∈ ta_up x, ((ta_thr D L).card - 1) * ((ta_thr D L).card - 1 + 1) ≤ 120 :=
      hconv
    omega

/-- The local bound (2) of Theorem A, cleared of denominators: with `d = deg(x)`,
`14 p + 18 s + 4959 ≤ 21 d (d - 1) + 383 d`
(equivalently `14 p + 18 s - 21 e^2 ≤ 740 e` with `e = d - 9`). -/
theorem ta_local_bound (hq : Fintype.card K = 2) (hV : finrank K V = 7)
    {D : Finset (Submodule K V)} (hdim : ∀ B ∈ D, finrank K B = 4)
    (hcov : ∀ L : Submodule K V, finrank K L = 2 → ∃ B ∈ D, L ≤ B) {x : Submodule K V}
    (hx : finrank K x = 1) :
    14 * (ta_pairs (ta_thr D x) 2).card + 18 * (ta_pairs (ta_thr D x) 3).card + 4959 ≤
      21 * ((ta_thr D x).card * ((ta_thr D x).card - 1)) + 383 * (ta_thr D x).card := by
  have hS : ∀ B ∈ ta_thr D x, finrank K B = 4 := fun B hB => hdim B (ta_mem_thr.mp hB).1
  have hge := ta_deg_ge hq hV hdim hcov hx
  have hcp := ta_card_pairs hV (ta_thr D x) hS
  by_cases h9 : (ta_thr D x).card = 9
  · obtain ⟨hp, hs⟩ := ta_A1c hq hV hdim hcov hx h9
    rw [hp, hs, h9]
  by_cases h10 : (ta_thr D x).card = 10
  · have h := ta_A2 hq hV hdim hcov hx h10
    rw [h10]
    omega
  by_cases h11 : (ta_thr D x).card = 11
  · have h := ta_A3 hq hV hdim hcov hx h11
    rw [h11]
    omega
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 12 ≤ (ta_thr D x).card by omega)
    rw [he] at hcp ⊢
    rw [show 12 + e - 1 = 11 + e by omega] at hcp ⊢
    nlinarith [hcp, Nat.zero_le e, Nat.zero_le (ta_pairs (ta_thr D x) 1).card]

end CqCover
