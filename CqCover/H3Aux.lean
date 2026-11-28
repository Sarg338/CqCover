/-
Arithmetic for the case m = 3 of the hypothesis (H_m) (`H3.lean`): the constants of `HSetup.lean`
at m = 3 (X = q^3) as explicit rational functions of q, the three inequalities
`A·E' < R'`, `B·E' < R'`, `C·E' < R'` for q ≥ 4, and the numerical values at q = 3.

At m = 3 every `theta` that occurs has a fixed index (1, 2, 3, 4, 7), so the constants are
obtained directly from the definitions (no closed form `(q^j - 1)/(q - 1)` is needed):

  E' = q^6 + q^5 + q^4 + q^3 - q - 1,
  R' = q^11 + q^10 + 2q^8 + 4q^7 + 2q^6 - 2q^5 - q^4 + 2q^3 + q^2 - q - 1,
  ω' = q/(q+1),  ω'' = q(q+1)/(q^2+q+1),  μ = q/((q^2+q+1)(q+1)),  λ = q^2/(q^2+q+1),
  A = q^2 (q^2+q+1)(q^3 - 2q^2 + q - 1)/((q+1)(q-1)),
  B = (q^8 + q^7 + 3q^6 + 3q^5 + 3q^4 + 2q^3 + q^2)/((q^2+q+1)(q+1)),
  C = 2q^3 + 1 + q^3 (q^3+1)/(q+1).

Each inequality is proved as in `HCert.lean`: multiply by the (positive) denominator, substitute
q = 4 + r, expand; the difference is a polynomial in r with positive coefficients.  (For A and B
the same holds with q = 3 + r; for C the inequality is false at q = 3: R' - C·E' = -3528.)

This file contains no geometry.
-/
import Mathlib
import CqCover.HSetup

namespace CqCover

/-! ### `theta` at the indices that occur for m = 3 -/

theorem h3_theta_two (q : ℕ) : (theta q 2 : ℚ) = (q : ℚ) + 1 := by
  unfold theta
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem h3_theta_three (q : ℕ) : (theta q 3 : ℚ) = (q : ℚ) ^ 2 + (q : ℚ) + 1 := by
  unfold theta
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem h3_theta_four (q : ℕ) : (theta q 4 : ℚ) = (q : ℚ) ^ 3 + (q : ℚ) ^ 2 + (q : ℚ) + 1 := by
  unfold theta
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem h3_theta_seven (q : ℕ) :
    (theta q 7 : ℚ) = (q : ℚ) ^ 6 + (q : ℚ) ^ 5 + (q : ℚ) ^ 4 + (q : ℚ) ^ 3 + (q : ℚ) ^ 2 +
      (q : ℚ) + 1 := by
  unfold theta
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-! ### The constants at m = 3 -/

/-- `E' = q^6 + q^5 + q^4 + q^3 - q - 1` at m = 3. -/
theorem h3_Ep (q : ℕ) :
    hEp q 3 = (q : ℚ) ^ 6 + (q : ℚ) ^ 5 + (q : ℚ) ^ 4 + (q : ℚ) ^ 3 - (q : ℚ) - 1 := by
  have h : hEp q 3 = (q : ℚ) ^ 3 * (theta q 4 : ℚ) - (q : ℚ) - 1 := rfl
  rw [h, h3_theta_four]
  ring

/-- `R' = q^11 + q^10 + 2q^8 + 4q^7 + 2q^6 - 2q^5 - q^4 + 2q^3 + q^2 - q - 1` at m = 3. -/
theorem h3_Rp (q : ℕ) :
    hRp q 3 = (q : ℚ) ^ 11 + (q : ℚ) ^ 10 + 2 * (q : ℚ) ^ 8 + 4 * (q : ℚ) ^ 7 + 2 * (q : ℚ) ^ 6 -
      2 * (q : ℚ) ^ 5 - (q : ℚ) ^ 4 + 2 * (q : ℚ) ^ 3 + (q : ℚ) ^ 2 - (q : ℚ) - 1 := by
  have h : hRp q 3 = (theta q 7 : ℚ) * ((q : ℚ) ^ 3 * ((q : ℚ) ^ 3 + 1)) +
      (2 * (q : ℚ) ^ 3 + 1) * hEp q 3 -
      (theta q 1 : ℚ) * ((hBlocks q 3 : ℚ) * ((hBlocks q 3 : ℚ) - 1)) := rfl
  have hb : (hBlocks q 3 : ℚ) = (q : ℚ) ^ 6 + 2 * (q : ℚ) ^ 3 + (q : ℚ) ^ 2 := by
    unfold hBlocks
    push_cast
    ring
  rw [h, h3_theta_seven, h3_Ep, theta_one, hb]
  push_cast
  ring

/-- `ω' = q/(q+1)` at m = 3. -/
theorem h3_Om0 (q : ℕ) : hOm0 q 3 = (q : ℚ) / ((q : ℚ) + 1) := by
  have h : hOm0 q 3 = (q : ℚ) ^ 1 / (theta q 2 : ℚ) := rfl
  rw [h, h3_theta_two, pow_one]

/-- `ω'' = q(q+1)/(q^2+q+1)` at m = 3. -/
theorem h3_Om1 (q : ℕ) :
    hOm1 q 3 = (q : ℚ) * ((q : ℚ) + 1) / ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
  have h : hOm1 q 3 = (q : ℚ) ^ 1 * ((q : ℚ) + 1) / (theta q 3 : ℚ) := rfl
  rw [h, h3_theta_three, pow_one]

/-- `μ = q/((q^2+q+1)(q+1))` at m = 3. -/
theorem h3_Mu (q : ℕ) (hq : 0 < q) :
    hMu q 3 = (q : ℚ) / (((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) + 1)) := by
  have h0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (q : ℚ) ^ 2 + (q : ℚ) + 1 ≠ 0 := by positivity
  rw [hMu, h3_Om0, h3_Om1]
  field_simp
  ring

/-- `λ = q^2/(q^2+q+1)` at m = 3. -/
theorem h3_Lam (q : ℕ) (hq : 0 < q) :
    hLam q 3 = (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
  have h0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (q : ℚ) ^ 2 + (q : ℚ) + 1 ≠ 0 := by positivity
  rw [hLam, h3_Om0, h3_Mu q hq]
  field_simp
  ring

/-- `A = q^2 (q^2+q+1)(q^3 - 2q^2 + q - 1)/((q+1)(q-1))` at m = 3. -/
theorem h3_constA (q : ℕ) (hq : 2 ≤ q) :
    hConstA q 3 = (q : ℚ) ^ 2 * ((q : ℚ) ^ 2 + (q : ℚ) + 1) *
      ((q : ℚ) ^ 3 - 2 * (q : ℚ) ^ 2 + (q : ℚ) - 1) / (((q : ℚ) + 1) * ((q : ℚ) - 1)) := by
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have h3 : (q : ℚ) - 1 ≠ 0 := by linarith
  rw [hConstA, h3_Om0, h3_theta_three]
  field_simp
  ring

/-- `B = (q^8 + q^7 + 3q^6 + 3q^5 + 3q^4 + 2q^3 + q^2)/((q^2+q+1)(q+1))` at m = 3. -/
theorem h3_constB (q : ℕ) (hq : 0 < q) :
    hConstB q 3 = ((q : ℚ) ^ 8 + (q : ℚ) ^ 7 + 3 * (q : ℚ) ^ 6 + 3 * (q : ℚ) ^ 5 +
      3 * (q : ℚ) ^ 4 + 2 * (q : ℚ) ^ 3 + (q : ℚ) ^ 2) /
        (((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) + 1)) := by
  have h0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have h0' : (q : ℚ) ≠ 0 := h0.ne'
  have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (q : ℚ) ^ 2 + (q : ℚ) + 1 ≠ 0 := by positivity
  have h : hConstB q 3 = (hLam q 3 * (((q : ℚ) ^ 3 + (q : ℚ) + 1) * ((q : ℚ) ^ 3 + (q : ℚ))) +
      hMu q 3 * (((q : ℚ) - 1) * ((q : ℚ) ^ 3 + (q : ℚ) + 1) * (theta q 3 : ℚ) +
        ((q : ℚ) + 1) * (theta q 4 : ℚ)) - (q : ℚ) ^ 2) / (q : ℚ) := rfl
  rw [h, h3_Lam q hq, h3_Mu q hq, h3_theta_three, h3_theta_four]
  field_simp
  ring

/-! ### The three inequalities for q ≥ 4, m = 3 -/

/-- `A·E' < R'` for `q ≥ 4`, `m = 3`.  With `q = 4 + r`:
`R'·(q+1)(q-1) - q^2 (q^2+q+1)(q^3-2q^2+q-1)·E'` is a polynomial in `r` with positive
coefficients (constant term 17767125). -/
theorem h3_ineq_A (q : ℕ) (hq : 4 ≤ q) : hConstA q 3 * hEp q 3 < hRp q 3 := by
  have hq' : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpos : (0 : ℚ) < ((q : ℚ) + 1) * ((q : ℚ) - 1) := mul_pos (by linarith) (by linarith)
  rw [h3_constA q (by omega), h3_Ep, h3_Rp, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (q : ℚ) = 4 + r := ⟨(q : ℚ) - 4, by ring⟩
  have hr0 : 0 ≤ r := by linarith
  rw [hr]
  have e : ((4 + r) ^ 11 + (4 + r) ^ 10 + 2 * (4 + r) ^ 8 + 4 * (4 + r) ^ 7 + 2 * (4 + r) ^ 6 -
      2 * (4 + r) ^ 5 - (4 + r) ^ 4 + 2 * (4 + r) ^ 3 + (4 + r) ^ 2 - (4 + r) - 1) *
        ((4 + r + 1) * (4 + r - 1)) -
      (4 + r) ^ 2 * ((4 + r) ^ 2 + (4 + r) + 1) * ((4 + r) ^ 3 - 2 * (4 + r) ^ 2 + (4 + r) - 1) *
        ((4 + r) ^ 6 + (4 + r) ^ 5 + (4 + r) ^ 4 + (4 + r) ^ 3 - (4 + r) - 1) =
      17767125 + 51213865 * r + 68148813 * r ^ 2 + 55364060 * r ^ 3 + 30581548 * r ^ 4 +
        12096971 * r ^ 5 + 3512233 * r ^ 6 + 753725 * r ^ 7 + 118576 * r ^ 8 + 13327 * r ^ 9 +
        1015 * r ^ 10 + 47 * r ^ 11 + r ^ 12 := by
    ring
  have hN : (0 : ℚ) < 17767125 + 51213865 * r + 68148813 * r ^ 2 + 55364060 * r ^ 3 +
      30581548 * r ^ 4 + 12096971 * r ^ 5 + 3512233 * r ^ 6 + 753725 * r ^ 7 + 118576 * r ^ 8 +
      13327 * r ^ 9 + 1015 * r ^ 10 + 47 * r ^ 11 + r ^ 12 := by
    positivity
  linarith

/-- `B·E' < R'` for `q ≥ 4`, `m = 3`.  With `q = 4 + r`:
`R'·(q^2+q+1)(q+1) - (q^8+q^7+3q^6+3q^5+3q^4+2q^3+q^2)·E'` is a polynomial in `r` with positive
coefficients (constant term 38105555). -/
theorem h3_ineq_B (q : ℕ) (hq : 4 ≤ q) : hConstB q 3 * hEp q 3 < hRp q 3 := by
  have hq' : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpos : (0 : ℚ) < ((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) + 1) := by positivity
  rw [h3_constB q (by omega), h3_Ep, h3_Rp, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (q : ℚ) = 4 + r := ⟨(q : ℚ) - 4, by ring⟩
  have hr0 : 0 ≤ r := by linarith
  rw [hr]
  have e : ((4 + r) ^ 11 + (4 + r) ^ 10 + 2 * (4 + r) ^ 8 + 4 * (4 + r) ^ 7 + 2 * (4 + r) ^ 6 -
      2 * (4 + r) ^ 5 - (4 + r) ^ 4 + 2 * (4 + r) ^ 3 + (4 + r) ^ 2 - (4 + r) - 1) *
        (((4 + r) ^ 2 + (4 + r) + 1) * (4 + r + 1)) -
      ((4 + r) ^ 8 + (4 + r) ^ 7 + 3 * (4 + r) ^ 6 + 3 * (4 + r) ^ 5 + 3 * (4 + r) ^ 4 +
        2 * (4 + r) ^ 3 + (4 + r) ^ 2) *
        ((4 + r) ^ 6 + (4 + r) ^ 5 + (4 + r) ^ 4 + (4 + r) ^ 3 - (4 + r) - 1) =
      38105555 + 133607341 * r + 214709646 * r ^ 2 + 209488980 * r ^ 3 + 138520625 * r ^ 4 +
        65580910 * r ^ 5 + 22880989 * r ^ 6 + 5959073 * r ^ 7 + 1158917 * r ^ 8 +
        166284 * r ^ 9 + 17115 * r ^ 10 + 1197 * r ^ 11 + 51 * r ^ 12 + r ^ 13 := by
    ring
  have hN : (0 : ℚ) < 38105555 + 133607341 * r + 214709646 * r ^ 2 + 209488980 * r ^ 3 +
      138520625 * r ^ 4 + 65580910 * r ^ 5 + 22880989 * r ^ 6 + 5959073 * r ^ 7 +
      1158917 * r ^ 8 + 166284 * r ^ 9 + 17115 * r ^ 10 + 1197 * r ^ 11 + 51 * r ^ 12 +
      r ^ 13 := by
    positivity
  linarith

/-- `C·E' < R'` for `q ≥ 4`, `m = 3`.  With `q = 4 + r`:
`R'·(q+1) - ((2q^3+1)(q+1) + q^3(q^3+1))·E'` is a polynomial in `r` with positive coefficients
(constant term 1112400).  (At `q = 3` the inequality is false: `R' - C·E' = -3528`.) -/
theorem h3_ineq_C (q : ℕ) (hq : 4 ≤ q) : hConstC q 3 * hEp q 3 < hRp q 3 := by
  have hq' : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpos : (0 : ℚ) < (q : ℚ) + 1 := by positivity
  have hC : hConstC q 3 = ((2 * (q : ℚ) ^ 3 + 1) * ((q : ℚ) + 1) +
      (q : ℚ) ^ 3 * ((q : ℚ) ^ 3 + 1)) / ((q : ℚ) + 1) := by
    unfold hConstC
    field_simp
  rw [hC, h3_Ep, h3_Rp, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (q : ℚ) = 4 + r := ⟨(q : ℚ) - 4, by ring⟩
  have hr0 : 0 ≤ r := by linarith
  rw [hr]
  have e : ((4 + r) ^ 11 + (4 + r) ^ 10 + 2 * (4 + r) ^ 8 + 4 * (4 + r) ^ 7 + 2 * (4 + r) ^ 6 -
      2 * (4 + r) ^ 5 - (4 + r) ^ 4 + 2 * (4 + r) ^ 3 + (4 + r) ^ 2 - (4 + r) - 1) *
        (4 + r + 1) -
      ((2 * (4 + r) ^ 3 + 1) * (4 + r + 1) + (4 + r) ^ 3 * ((4 + r) ^ 3 + 1)) *
        ((4 + r) ^ 6 + (4 + r) ^ 5 + (4 + r) ^ 4 + (4 + r) ^ 3 - (4 + r) - 1) =
      1112400 + 4064760 * r + 6279741 * r ^ 2 + 5565797 * r ^ 3 + 3189448 * r ^ 4 +
        1251053 * r ^ 5 + 344536 * r ^ 6 + 66849 * r ^ 7 + 8977 * r ^ 8 + 796 * r ^ 9 +
        42 * r ^ 10 + r ^ 11 := by
    ring
  have hN : (0 : ℚ) < 1112400 + 4064760 * r + 6279741 * r ^ 2 + 5565797 * r ^ 3 +
      3189448 * r ^ 4 + 1251053 * r ^ 5 + 344536 * r ^ 6 + 66849 * r ^ 7 + 8977 * r ^ 8 +
      796 * r ^ 9 + 42 * r ^ 10 + r ^ 11 := by
    positivity
  linarith

/-! ### The values at q = 3, m = 3 -/

/-- `E' = 1076` for `q = 3`, `m = 3`. -/
theorem h3_Ep_three : hEp 3 3 = 1076 := by
  rw [h3_Ep]
  norm_num

/-- `R' = 259016` for `q = 3`, `m = 3` (so `R'/E' = 64754/269 ≈ 240.72`). -/
theorem h3_Rp_three : hRp 3 3 = 259016 := by
  rw [h3_Rp]
  norm_num

/-- `A = 1287/8 = 160.875` for `q = 3`, `m = 3`. -/
theorem h3_constA_three : hConstA 3 3 = 1287 / 8 := by
  rw [h3_constA 3 (by norm_num)]
  norm_num

/-- `B = 5985/26 ≈ 230.19` for `q = 3`, `m = 3`. -/
theorem h3_constB_three : hConstB 3 3 = 5985 / 26 := by
  rw [h3_constB 3 (by norm_num)]
  norm_num

/-- `λ = 9/13` for `q = 3`, `m = 3`. -/
theorem h3_Lam_three : hLam 3 3 = 9 / 13 := by
  rw [h3_Lam 3 (by norm_num)]
  norm_num

/-- `μ = 3/52` for `q = 3`, `m = 3`. -/
theorem h3_Mu_three : hMu 3 3 = 3 / 52 := by
  rw [h3_Mu 3 (by norm_num)]
  norm_num

/-- `θ_2 = 13` for `q = 3` (`theta 3 3`). -/
theorem h3_theta_three_three : (theta 3 3 : ℚ) = 13 := by
  rw [h3_theta_three]
  norm_num

end CqCover

#print axioms CqCover.h3_ineq_A
#print axioms CqCover.h3_ineq_B
#print axioms CqCover.h3_ineq_C
#print axioms CqCover.h3_constB_three
