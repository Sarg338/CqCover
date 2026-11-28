/-
Lemma 6 of `Cq_family_general_m.md` (§6, 2m-dimensional subspaces), stated in `V`.

  Let G be a 2m-space, y a point of G, and g the sum of μ(L) - 1 over the lines L through y
  inside G.  Let T be the number of pairs (H, B') with H a hyperplane containing G and B' a block
  through y inside H.  Then  g = e(y) θ_(m-2) + q^(m-1) (T - 1).  In particular, if T = 0 then
  e(y) ≥ q.
(θ_(m-2) of the note is `theta q (m-1)` here; "block" means an index of the family.)

Proof (the note's, with the quotient `V/y` replaced by the lines of `V` through `P`): add
`slice_hyperplane` over the hyperplanes `H ⊇ G`.  There are `theta q (m-1)` of them and the numbers
`τ` add up to `pairCount`.  On the other side a line through `P` lies in `theta q (m-1)` of these
hyperplanes if it is inside `G` and in `theta q (m-2)` of them otherwise, so the sum is
`theta q (m-2) · (slice_total) + q^(m-2) · g`.  The identities (I1), (I2), (I3) and cancelling
`q^(m-2)` give the formula.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Lemma3Aux
import CqCover.Lemma4

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- `T` of Lemma 6: the number of pairs (hyperplane `H ⊇ G`, index `i`) with `P ≤ B i ≤ H`. -/
noncomputable def pairCount (c : Config K V ι m) (G P : Submodule K V) : ℕ :=
  Nat.card {p : Submodule K V × ι //
    finrank K p.1 + 1 = finrank K V ∧ G ≤ p.1 ∧ P ≤ c.B p.2 ∧ c.B p.2 ≤ p.1}

/-! ### Helper lemmas -/

omit [Fintype K] in
/-- A line `L` through a point `P` of `G` that is not inside `G` spans with `G` a subspace of
dimension `dim G + 1`. -/
theorem l6_finrank_sup_line {G P L : Submodule K V} (hP : finrank K P = 1) (hPG : P ≤ G)
    (hL : finrank K L = 2) (hPL : P ≤ L) (hLG : ¬ L ≤ G) :
    finrank K (G ⊔ L : Submodule K V) = finrank K G + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq G L
  have h2 : finrank K (G ⊓ L : Submodule K V) < finrank K L :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_right fun h => hLG (inf_eq_right.mp h))
  have h3 : finrank K P ≤ finrank K (G ⊓ L : Submodule K V) :=
    Submodule.finrank_mono (le_inf hPG hPL)
  omega

open Classical in
/-- The number of hyperplanes through `G` that contain a line `L` through the point `P` of `G`:
`theta q (n - dim G)` if `L` is inside `G`, and `theta q (n - dim G - 1)` otherwise. -/
theorem l6_card_hyperplanes_line {G P L : Submodule K V} (hP : finrank K P = 1) (hPG : P ≤ G)
    (hL : finrank K L = 2) (hPL : P ≤ L) :
    (((hyperplanes K V).filter (fun H => G ≤ H)).filter (fun H => L ≤ H)).card =
      if L ≤ G then theta (Fintype.card K) (finrank K V - finrank K G)
      else theta (Fintype.card K) (finrank K V - (finrank K G + 1)) := by
  rw [Finset.filter_filter]
  simp only [← sup_le_iff]
  rw [card_hyperplanes_ge]
  split_ifs with h
  · rw [sup_eq_left.mpr h]
  · rw [l6_finrank_sup_line hP hPG hL hPL h]

open Classical in
/-- Exchange of summation: the sum over the hyperplanes `H ⊇ G` of the sum of `ε` over the lines
through `P` inside `H` is the sum over all lines `L` through `P` of `ε(L)` times the number of
hyperplanes through `G` and `L`. -/
theorem l6_exchange (c : Config K V ι m) (G P : Submodule K V) :
    ∑ H ∈ (hyperplanes K V).filter (fun H => G ≤ H), ∑ L ∈ linesIn P H, eps c L =
      ∑ L ∈ linesIn P ⊤,
        ((((hyperplanes K V).filter (fun H => G ≤ H)).filter (fun H => L ≤ H)).card : ℤ) *
          eps c L := by
  rw [Finset.sum_comm'
    (s' := fun L => ((hyperplanes K V).filter (fun H => G ≤ H)).filter (fun H => L ≤ H))
    (t' := linesIn P ⊤)]
  · refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro H L
    simp only [Finset.mem_filter, mem_linesIn, le_top, and_true]
    tauto

open Classical in
/-- `pairCount` is the sum, over the hyperplanes `H ⊇ G`, of the number `τ` of indices `i` with
`P ≤ B i ≤ H`. -/
theorem l6_pairCount_eq (c : Config K V ι m) (G P : Submodule K V) :
    pairCount c G P = ∑ H ∈ (hyperplanes K V).filter (fun H => G ≤ H),
      Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H} := by
  rw [pairCount, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.univ_product_univ,
    Finset.card_filter, Finset.sum_product, hyperplanes, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [h.1, h.2]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right_iff]
    intro h2
    exact absurd ⟨h2.1, h2.2.1⟩ h

omit [Module.Finite K V] in
/-- `ε(L) ≥ 0` for a line `L`: every line lies in a block. -/
theorem l6_eps_nonneg (c : Config K V ι m) {L : Submodule K V} (hL : finrank K L = 2) :
    0 ≤ eps c L := by
  obtain ⟨i, hi⟩ := c.cover L hL
  have : Nonempty {i : ι // L ≤ c.B i} := ⟨⟨i, hi⟩⟩
  have h : 0 < deg c.B L := Nat.card_pos
  unfold eps
  omega

/-! ### Lemma 6 -/

/-- Lemma 6. -/
theorem slice_2m (c : Config K V ι m) (G : Submodule K V) (hG : finrank K G = 2 * m)
    (P : Submodule K V) (hP : finrank K P = 1) (hPG : P ≤ G) :
    ∑ L ∈ linesIn P G, eps c L =
      exc c P * (theta (Fintype.card K) (m - 1) : ℤ) +
        (Fintype.card K : ℤ) ^ (m - 1) * ((pairCount c G P : ℤ) - 1) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  have hq0 : (0 : ℤ) < (Fintype.card K : ℤ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hV : finrank K V = 8 + 3 * r := by
    have := c.dimV
    omega
  have hG' : finrank K G = 6 + 2 * r := by omega
  -- the sum over the hyperplanes through `G`, by `slice_hyperplane`
  have hA : ∑ H ∈ (hyperplanes K V).filter (fun H => G ≤ H), ∑ L ∈ linesIn P H, eps c L =
      (theta (Fintype.card K) (2 + r) : ℤ) *
          ((Fintype.card K : ℤ) ^ (3 + r) * (theta (Fintype.card K) r : ℤ) +
            exc c P * (theta (Fintype.card K) (3 + 2 * r) : ℤ)) +
        (pairCount c G P : ℤ) * (Fintype.card K : ℤ) ^ (3 + 2 * r) := by
    have hterm : ∀ H ∈ (hyperplanes K V).filter (fun H => G ≤ H),
        ∑ L ∈ linesIn P H, eps c L =
          ((Fintype.card K : ℤ) ^ (3 + r) * (theta (Fintype.card K) r : ℤ) +
            exc c P * (theta (Fintype.card K) (3 + 2 * r) : ℤ)) +
          (Nat.card {i : ι // P ≤ c.B i ∧ c.B i ≤ H} : ℤ) *
            (Fintype.card K : ℤ) ^ (3 + 2 * r) := by
      intro H hH
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH
      have h := slice_hyperplane c P hP H (mem_hyperplanes.mp hH1) (hPG.trans hH2)
      rw [show 3 + r - 3 = r by omega, show 2 * (3 + r) - 3 = 3 + 2 * r by omega] at h
      exact h
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      card_hyperplanes_ge, ← Finset.sum_mul, l6_pairCount_eq, hV, hG',
      show 8 + 3 * r - (6 + 2 * r) = 2 + r by omega]
    push_cast
    ring
  -- the same sum, by exchanging the summation
  have hB : ∑ H ∈ (hyperplanes K V).filter (fun H => G ≤ H), ∑ L ∈ linesIn P H, eps c L =
      (theta (Fintype.card K) (1 + r) : ℤ) * ∑ L ∈ linesIn P ⊤, eps c L +
        (Fintype.card K : ℤ) ^ (1 + r) * ∑ L ∈ linesIn P G, eps c L := by
    rw [l6_exchange]
    have hterm : ∀ L ∈ linesIn P ⊤,
        ((((hyperplanes K V).filter (fun H => G ≤ H)).filter (fun H => L ≤ H)).card : ℤ) *
            eps c L =
          (theta (Fintype.card K) (1 + r) : ℤ) * eps c L +
            (if L ≤ G then (Fintype.card K : ℤ) ^ (1 + r) * eps c L else 0) := by
      intro L hL
      obtain ⟨hL2, hPL, -⟩ := mem_linesIn.mp hL
      rw [l6_card_hyperplanes_line hP hPG hL2 hPL, hV, hG']
      split_ifs with h
      · rw [show 8 + 3 * r - (6 + 2 * r) = 1 + r + 1 by omega, theta_succ]
        push_cast
        ring
      · rw [show 8 + 3 * r - (6 + 2 * r + 1) = 1 + r by omega]
        ring
    have hfilter : (linesIn P ⊤).filter (fun L => L ≤ G) = linesIn P G := by
      ext L
      simp only [Finset.mem_filter, mem_linesIn, le_top, and_true]
      tauto
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      ← Finset.mul_sum, hfilter]
  have hT := slice_total c P hP
  rw [show 3 + r - 2 = 1 + r by omega, show 2 * (3 + r) - 2 = 4 + 2 * r by omega] at hT
  rw [hT] at hB
  -- (I2), (I3), (I1)
  have i2 : (theta (Fintype.card K) (1 + r) : ℤ) ^ 2 =
      (theta (Fintype.card K) r : ℤ) * (theta (Fintype.card K) (2 + r) : ℤ) +
        (Fintype.card K : ℤ) ^ r := by
    have h := theta_sq (Fintype.card K) r
    rw [show r + 1 = 1 + r by omega, show r + 2 = 2 + r by omega] at h
    exact_mod_cast h
  have i3 : (theta (Fintype.card K) (2 + r) : ℤ) * (theta (Fintype.card K) (3 + 2 * r) : ℤ) +
        (theta (Fintype.card K) (1 + r) : ℤ) =
      (theta (Fintype.card K) (1 + r) : ℤ) * (theta (Fintype.card K) (4 + 2 * r) : ℤ) +
        (theta (Fintype.card K) (3 + 2 * r) : ℤ) := by
    have h := theta_cross (Fintype.card K) (1 + r) (2 + 2 * r)
    rw [show 1 + r + 1 = 2 + r by omega, show 2 + 2 * r + 1 = 3 + 2 * r by omega,
      show 2 + 2 * r + 2 = 4 + 2 * r by omega] at h
    exact_mod_cast h
  have i1 : (theta (Fintype.card K) (3 + 2 * r) : ℤ) =
      (theta (Fintype.card K) (1 + r) : ℤ) +
        (Fintype.card K : ℤ) ^ (1 + r) * (theta (Fintype.card K) (2 + r) : ℤ) := by
    have h := theta_add (Fintype.card K) (1 + r) (2 + r)
    rw [show 1 + r + (2 + r) = 3 + 2 * r by omega] at h
    exact_mod_cast h
  rw [show 3 + r - 1 = 2 + r by omega]
  have key : (Fintype.card K : ℤ) ^ (1 + r) * ∑ L ∈ linesIn P G, eps c L =
      (Fintype.card K : ℤ) ^ (1 + r) *
        (exc c P * (theta (Fintype.card K) (2 + r) : ℤ) +
          (Fintype.card K : ℤ) ^ (2 + r) * ((pairCount c G P : ℤ) - 1)) := by
    linear_combination hA - hB - (Fintype.card K : ℤ) ^ (3 + r) * i2 + exc c P * i3 +
      exc c P * i1
  exact mul_left_cancel₀ (pow_pos hq0 _).ne' key

/-- Lemma 6, consequence: if `T = 0` then `e(y) ≥ q`. -/
theorem exc_ge_of_pairCount_zero (c : Config K V ι m) (G : Submodule K V)
    (hG : finrank K G = 2 * m) (P : Submodule K V) (hP : finrank K P = 1) (hPG : P ≤ G)
    (hT : pairCount c G P = 0) : (Fintype.card K : ℤ) ≤ exc c P := by
  have h := slice_2m c G hG P hP hPG
  rw [hT] at h
  have hnn : 0 ≤ ∑ L ∈ linesIn P G, eps c L :=
    Finset.sum_nonneg fun L hL => l6_eps_nonneg c (mem_linesIn.mp hL).1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [show 3 + r - 1 = 2 + r by omega] at h
  have hpred : (Fintype.card K : ℤ) * (theta (Fintype.card K) (2 + r) : ℤ) + 1 =
      (theta (Fintype.card K) (2 + r) : ℤ) + (Fintype.card K : ℤ) ^ (2 + r) := by
    exact_mod_cast theta_mul_pred (Fintype.card K) (2 + r)
  have hθ : (0 : ℤ) < (theta (Fintype.card K) (2 + r) : ℤ) := by
    exact_mod_cast theta_pos (q := Fintype.card K) (j := 2 + r) (by omega)
  by_contra hlt
  have hle : exc c P ≤ (Fintype.card K : ℤ) - 1 := by omega
  have hmul : exc c P * (theta (Fintype.card K) (2 + r) : ℤ) ≤
      ((Fintype.card K : ℤ) - 1) * (theta (Fintype.card K) (2 + r) : ℤ) :=
    mul_le_mul_of_nonneg_right hle hθ.le
  push_cast at h
  linarith

end CqCover

#print axioms CqCover.slice_2m
#print axioms CqCover.exc_ge_of_pairCount_zero
