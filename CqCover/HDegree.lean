/-
`Hm_all_m.md`, §1 "Degrees": every point lies in at least `X + 1 = q^m + 1` blocks, and the total
excess is `E' = Σ_x e(x) = b θ_(2m-3) - (X+1) θ_(3m-3) = q^3 θ_(2m-3) - q - 1 > 0`.

Index shift: θ_(3m-3), θ_(2m-3), θ_(3m-4), θ_(2m-4), θ_(m-1) of the note are `theta q (3m-2)`,
`theta q (2m-2)`, `theta q (3m-3)`, `theta q (2m-3)`, `theta q m` here.
All statements hold for `3 ≤ m` (the hypothesis of `HConfig`).
-/
import Mathlib
import CqCover.HSetup

open Module

namespace CqCover

/-- "(X+1) θ_(3m-3) = (X^2+X+q^2) θ_(2m-3) + q + 1" of the note (from (I1) three times:
`(X+1) θ_(m-1) = θ_(2m-1) = θ_1 + q^2 θ_(2m-3)` and `θ_(3m-3) = θ_(m-1) + X θ_(2m-3)`). -/
theorem hTheta_degree_identity (q m : ℕ) (hm : 2 ≤ m) :
    (q ^ m + 1) * theta q (3 * m - 2) =
      (q ^ (2 * m) + q ^ m + q ^ 2) * theta q (2 * m - 2) + q + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 := theta_add q (2 + k) (2 + 2 * k)
  have h2 := theta_add q (2 + k) (2 + k)
  have h3 := theta_add q 2 (2 + 2 * k)
  have h4 := theta_two q
  rw [show 2 + k + (2 + k) = 2 + (2 + 2 * k) by omega, h3, h4] at h2
  rw [show 3 * (2 + k) - 2 = 2 + k + (2 + 2 * k) by omega,
    show 2 * (2 + k) - 2 = 2 + 2 * k by omega, h1,
    show q ^ (2 * (2 + k)) = q ^ (2 + k) * q ^ (2 + k) by ring]
  have e : (q ^ (2 + k) + 1) * (theta q (2 + k) + q ^ (2 + k) * theta q (2 + 2 * k)) =
      (theta q (2 + k) + q ^ (2 + k) * theta q (2 + k)) +
        (q ^ (2 + k) * q ^ (2 + k) + q ^ (2 + k)) * theta q (2 + 2 * k) := by ring
  rw [e, ← h2]
  ring

example : (2 ^ 3 + 1) * theta 2 (3 * 3 - 2) = (2 ^ (2 * 3) + 2 ^ 3 + 2 ^ 2) * theta 2 (2 * 3 - 2) + 2 + 1 := by
  decide

/-- `E' > 0` (for `q ≥ 2`, `m ≥ 2`). -/
theorem hEp_pos (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) : 0 < hEp q m := by
  have h1 : 1 ≤ theta q (2 * m - 2) := theta_pos (by omega)
  have h1' : (1 : ℚ) ≤ (theta q (2 * m - 2) : ℚ) := by exact_mod_cast h1
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  unfold hEp
  have h2 : (q : ℚ) ^ 3 * 1 ≤ (q : ℚ) ^ 3 * (theta q (2 * m - 2) : ℚ) :=
    mul_le_mul_of_nonneg_left h1' (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hq'),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hq')) (by linarith : (0 : ℚ) ≤ (q : ℚ))]

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- §1, Degrees: "There are θ_(3m-4) lines through a point x and a block through x contains
θ_(2m-4) of them; θ_(3m-4) = θ_(m-1) + X·θ_(2m-4) by (I1), so deg(x) ≥ X + 1."
(Same proof as `deg_ge` of `Lemma1.lean`, with `theta q (3m-3) = theta q m + q^m theta q (2m-3)`.) -/
theorem hDeg_ge (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    Fintype.card K ^ m + 1 ≤ deg c.B P := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [deg_eq_card]
  set q := Fintype.card K with hq
  set I := Finset.univ.filter (fun i => P ≤ c.B i) with hIdef
  set 𝓛 := linesThrough P with h𝓛
  -- double count of the pairs (block through P, line through P inside it)
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝓛) (t := I) (r := fun L i => L ≤ c.B i)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  have hN : ∀ i ∈ I, (𝓛.filter (fun L => L ≤ c.B i)).card = theta q (2 * (3 + r) - 3) := by
    intro i hi
    rw [card_linesThrough_le hP (Finset.mem_filter.mp hi).2, c.dimB]
    congr 1
  have hL : 𝓛.card = theta q (3 * (3 + r) - 3) := by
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
  have h2 := theta_add q (3 + r) (2 * (3 + r) - 3)
  rw [show 3 + r + (2 * (3 + r) - 3) = 3 * (3 + r) - 3 by omega] at h2
  have h3 : 0 < theta q (3 + r) := theta_pos (by omega)
  by_contra hlt
  have h4 : I.card ≤ q ^ (3 + r) := by omega
  have h5 := Nat.mul_le_mul_right (theta q (2 * (3 + r) - 3)) h4
  omega

/-- `e(x) ≥ 0`. -/
theorem hExc_nonneg (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    0 ≤ hExc c P := by
  have h := hDeg_ge c P hP
  have h' : ((Fintype.card K ^ m + 1 : ℕ) : ℤ) ≤ (deg c.B P : ℤ) := by exact_mod_cast h
  push_cast at h'
  unfold hExc
  linarith

/-- §1: "E' = Σ_x e(x) = b θ_(2m-3) - (X+1) θ_(3m-3) = q^3 θ_(2m-3) - q - 1" (the sum of `deg`
over the points is the number of incident (point, index) pairs, `b · theta q (2m-2)`; then
`hTheta_degree_identity`).  Stated in `ℚ`, the form used by the final assembly. -/
theorem hExc_sum (c : HConfig K V ι m) :
    ∑ P ∈ points K V, (hExc c P : ℚ) = hEp (Fintype.card K) m := by
  classical
  have hm := c.hm
  have hZ : ∑ P ∈ points K V, hExc c P =
      (Fintype.card K : ℤ) ^ 3 * (theta (Fintype.card K) (2 * m - 2) : ℤ) -
        (Fintype.card K : ℤ) - 1 := by
    unfold hExc
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum, sum_deg_eq, card_points_univ,
      nsmul_eq_mul, c.dimV]
    have hB : ∀ i : ι, ((points K V).filter (fun P => P ≤ c.B i)).card =
        theta (Fintype.card K) (2 * m - 2) := fun i => by
      rw [card_points_filter_le, c.dimB]
    simp only [hB, Finset.sum_const, Finset.card_univ, smul_eq_mul, c.card, hBlocks]
    have hid := hTheta_degree_identity (Fintype.card K) m (by omega)
    have hid' : ((Fintype.card K : ℤ) ^ m + 1) * (theta (Fintype.card K) (3 * m - 2) : ℤ) =
        ((Fintype.card K : ℤ) ^ (2 * m) + (Fintype.card K : ℤ) ^ m + (Fintype.card K : ℤ) ^ 2) *
          (theta (Fintype.card K) (2 * m - 2) : ℤ) + (Fintype.card K : ℤ) + 1 := by
      exact_mod_cast hid
    push_cast
    linear_combination (-1 : ℤ) * hid'
  have h' := congrArg (Int.cast : ℤ → ℚ) hZ
  push_cast at h'
  rw [h']
  rfl

end CqCover

#print axioms CqCover.hTheta_degree_identity
#print axioms CqCover.hEp_pos
#print axioms CqCover.hDeg_ge
#print axioms CqCover.hExc_nonneg
#print axioms CqCover.hExc_sum
