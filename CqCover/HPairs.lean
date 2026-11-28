/-
`Hm_all_m.md`, §1 "Pairs": the identity (1),

    Σ_x [ M(x) - e(x)^2 ] = R',     M(x) = Σ_{j ≥ m-1} ω_j p_j(x),
    R' = θ_(3m-3) X (X+1) + (2X+1) E' - θ_(m-3) b (b-1).

Here the pairs are ordered pairs of different INDICES (`hPairs c P`), so a pair of equal blocks
with different indices is counted, with `j = 2m-2`; the identity is unchanged (such a pair lies on
`theta q (2m-2)` points and has weight `1/theta q (2m-2)` at each).  Holds for `3 ≤ m`.
(θ_(j-1) of the note is `theta q j`; it is positive because `j ≥ m-2 ≥ 1`.)
-/
import Mathlib
import CqCover.HSetup
import CqCover.HDegree

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- §1, Pairs: "since a pair meeting in dimension j is counted at θ_(j-1) points,
Σ_x Σ_j p_j(x)/θ_(j-1) = b(b-1)".  (Exchange the two sums: an ordered pair `(i, i')` of different
indices belongs to `hPairs c P` exactly for the `theta q (dim (B i ⊓ B i'))` points `P` of
`B i ⊓ B i'`, and there are `b (b - 1)` such pairs.) -/
theorem hSum_pairs_inv (c : HConfig K V ι m) :
    ∑ P ∈ points K V, ∑ p ∈ hPairs c P,
        (1 : ℚ) / (theta (Fintype.card K) (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V)) : ℚ) =
      (hBlocks (Fintype.card K) m : ℚ) * ((hBlocks (Fintype.card K) m : ℚ) - 1) := by
  classical
  have hm := c.hm
  rw [Finset.sum_comm' (s' := fun p : ι × ι =>
      (points K V).filter (fun P => P ≤ c.B p.1 ⊓ c.B p.2))
    (t' := (Finset.univ : Finset ι).offDiag)]
  · have hterm : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
        ∑ _P ∈ (points K V).filter (fun P => P ≤ c.B p.1 ⊓ c.B p.2),
          (1 : ℚ) / (theta (Fintype.card K)
            (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V)) : ℚ) = 1 := by
      intro p _
      rw [Finset.sum_const, card_points_filter_le, nsmul_eq_mul]
      have hpos : 0 < theta (Fintype.card K) (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V)) :=
        theta_pos (by have := (hInf_finrank_ge c p.1 p.2).1; omega)
      have hne : (theta (Fintype.card K)
          (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V)) : ℚ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      c.card, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  · intro P p
    simp only [hMem_pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      le_inf_iff]
    tauto

/-- §1: "Subtracting θ_(m-3) times the second equation from the sum over x of the first":
`Σ_x M(x) = Σ_x deg(x)(deg(x)-1) - θ_(m-3) b(b-1)`, with `deg(x)(deg(x)-1)` written as the number
of pairs `(hPairs c P).card` (`hPairs_card`). -/
theorem hSum_Msum (c : HConfig K V ι m) :
    ∑ P ∈ points K V, hMsum c P =
      ∑ P ∈ points K V, ((hPairs c P).card : ℚ) -
        (theta (Fintype.card K) (m - 2) : ℚ) *
          ((hBlocks (Fintype.card K) m : ℚ) * ((hBlocks (Fintype.card K) m : ℚ) - 1)) := by
  have hM : ∀ P ∈ points K V, hMsum c P = ((hPairs c P).card : ℚ) -
      (theta (Fintype.card K) (m - 2) : ℚ) * ∑ p ∈ hPairs c P,
        (1 : ℚ) / (theta (Fintype.card K) (finrank K (c.B p.1 ⊓ c.B p.2 : Submodule K V)) : ℚ) := by
    intro P _
    unfold hMsum hOmega
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [Finset.sum_congr rfl hM, Finset.sum_sub_distrib, ← Finset.mul_sum, hSum_pairs_inv]

/-- §1: "With deg = X + 1 + e: Σ_x deg(deg-1) = θ_(3m-3) X(X+1) + (2X+1) E' + Σ_x e(x)^2". -/
theorem hSum_deg_sq (c : HConfig K V ι m) :
    ∑ P ∈ points K V, ((hPairs c P).card : ℚ) =
      (theta (Fintype.card K) (3 * m - 2) : ℚ) *
          ((Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ m + 1)) +
        (2 * (Fintype.card K : ℚ) ^ m + 1) * hEp (Fintype.card K) m +
        ∑ P ∈ points K V, (hExc c P : ℚ) ^ 2 := by
  have hD : ∀ P ∈ points K V, ((hPairs c P).card : ℚ) =
      (Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ m + 1) +
        (2 * (Fintype.card K : ℚ) ^ m + 1) * (hExc c P : ℚ) + (hExc c P : ℚ) ^ 2 := by
    intro P _
    rw [hPairs_card_rat]
    ring
  rw [Finset.sum_congr rfl hD, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, hExc_sum, card_points_univ, c.dimV, nsmul_eq_mul]

/-- **Identity (1)** of the note: `Σ_x [ M(x) - e(x)^2 ] = R'`. -/
theorem hIdentity1 (c : HConfig K V ι m) :
    ∑ P ∈ points K V, (hMsum c P - (hExc c P : ℚ) ^ 2) = hRp (Fintype.card K) m := by
  rw [Finset.sum_sub_distrib, hSum_Msum, hSum_deg_sq]
  unfold hRp
  ring

end CqCover

#print axioms CqCover.hSum_pairs_inv
#print axioms CqCover.hIdentity1
