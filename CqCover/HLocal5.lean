/-
`Hm_all_m.md`, §2, local estimate (L5) "Bounds on M".

  Put i = j - m + 1 ≥ 0.  By (I1), θ_(j-1) = θ_(m-2+i) = θ_(m-3) + q^(m-2) θ_i, so ω_j = f(θ_i)
  with f(t) = q^(m-2) t/(θ_(m-3) + q^(m-2) t), a concave increasing function of t > 0.  Let
  ω' = f(1) = q^(m-2)/θ_(m-2), ω'' = f(q+1) = q^(m-2)(q+1)/θ_(m-1), μ = (ω'' - ω')/q, λ = ω' - μ.
  Then 0 < μ < ω', λ > 0, and
   - f(t) ≤ ω'·t for t ≥ 1, hence  M(x) ≤ ω' P(x);
   - f(t) ≤ λ + μ t for t = 1 and for all t ≥ q+1; the values t = θ_i are 1 or at least q+1;
     hence, with Σ_{j ≥ m-1} p_j(x) ≤ D_e,   M(x) ≤ λ D_e + μ P(x);
   - ω_j < 1, hence  M(x) ≤ D_e.

Here `M(x) = hMsum c P` is a sum over ALL ordered pairs of different indices through `P`; a pair
with `j = m-2` has `t = theta q 0 = 0` and `ω_j = 0 = f(0)`, and `0 ≤ λ + μ·0` because `λ > 0`.
With repetitions `j` goes up to `2m-2` (`t = theta q m`); the argument only uses that
`t = theta q (j+2-m)` is `0`, `1` or at least `q+1`.
Index shift: θ_(m-3), θ_(m-2), θ_(m-1), θ_i of the note are `theta q (m-2)`, `theta q (m-1)`,
`theta q m`, `theta q (j+2-m)` here.  Everything holds for `3 ≤ m` (so `theta q (m-2) > 0`).
-/
import Mathlib
import CqCover.HSetup
import CqCover.HDegree
import CqCover.HLocal1

open Module

namespace CqCover

/-! ### The function f and the numbers ω', μ, λ (no geometry) -/

/-- "By (I1), θ_(j-1) = θ_(m-2+i) = θ_(m-3) + q^(m-2) θ_i, so ω_j = f(θ_i)" (`i = j - m + 1`,
`θ_i = theta q (j+2-m)`). -/
theorem hOmega_eq_hF (q m j : ℕ) (hm : 3 ≤ m) (hj : m - 2 ≤ j) :
    hOmega q m j = hF q m (theta q (j + 2 - m)) := by
  have h := theta_add q (m - 2) (j + 2 - m)
  rw [show m - 2 + (j + 2 - m) = j by omega] at h
  have hpos : 0 < theta q j := theta_pos (by omega)
  have h' : (theta q j : ℚ) =
      (theta q (m - 2) : ℚ) + (q : ℚ) ^ (m - 2) * (theta q (j + 2 - m) : ℚ) := by
    exact_mod_cast h
  have hne : (theta q j : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold hOmega hF
  rw [← h', eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne]
  linarith

/-- `f(1) = ω'` (because `theta q (m-1) = theta q (m-2) + q^(m-2)`). -/
theorem hF_one (q m : ℕ) (hm : 3 ≤ m) : hF q m 1 = hOm0 q m := by
  have h := theta_succ q (m - 2)
  rw [show m - 2 + 1 = m - 1 by omega] at h
  have h' : (theta q (m - 1) : ℚ) = (theta q (m - 2) : ℚ) + (q : ℚ) ^ (m - 2) := by
    exact_mod_cast h
  unfold hF hOm0
  rw [h', mul_one]

/-- `f(q+1) = ω''` (because `theta q m = theta q (m-2) + q^(m-2) (q+1)`). -/
theorem hF_succ (q m : ℕ) (hm : 3 ≤ m) : hF q m ((q : ℚ) + 1) = hOm1 q m := by
  have h := theta_add q (m - 2) 2
  rw [show m - 2 + 2 = m by omega, theta_two] at h
  have h' : (theta q m : ℚ) = (theta q (m - 2) : ℚ) + (q : ℚ) ^ (m - 2) * ((q : ℚ) + 1) := by
    exact_mod_cast h
  unfold hF hOm1
  rw [h']

/-- `ω' > 0`. -/
theorem hOm0_pos (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) : 0 < hOm0 q m := by
  have h1 : 0 < theta q (m - 1) := theta_pos (by omega)
  have h1' : (0 : ℚ) < (theta q (m - 1) : ℚ) := by exact_mod_cast h1
  have hq' : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  unfold hOm0
  positivity

/-- Algebra behind `μ`: with `u₁ = c + a`, `u₂ = c + a(q+1)`:
`(a(q+1)/u₂ - a/u₁)/q = a c/(u₁ u₂)`. -/
theorem hAux_mu (a c q : ℚ) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) :
    (a * (q + 1) / (c + a * (q + 1)) - a / (c + a)) / q =
      a * c / ((c + a) * (c + a * (q + 1))) := by
  have h1 : c + a ≠ 0 := by positivity
  have h2 : c + a * (q + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Algebra behind `λ`: `a/u₁ - a c/(u₁ u₂) = a·a(q+1)/(u₁ u₂)`. -/
theorem hAux_lam (a c q : ℚ) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) :
    a / (c + a) - a * c / ((c + a) * (c + a * (q + 1))) =
      a * (a * (q + 1)) / ((c + a) * (c + a * (q + 1))) := by
  have h1 : c + a ≠ 0 := by positivity
  have h2 : c + a * (q + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Algebra behind the chord: with `u = c + a t`,
`λ + μ t - f(t) = c (u - u₁)(u - u₂)/(u u₁ u₂)`. -/
theorem hAux_chord (a c q t : ℚ) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (ht : 0 ≤ t) :
    a / (c + a) - a * c / ((c + a) * (c + a * (q + 1))) +
        a * c / ((c + a) * (c + a * (q + 1))) * t - a * t / (c + a * t) =
      c * (a * (t - 1)) * (a * (t - (q + 1))) / ((c + a * t) * (c + a) * (c + a * (q + 1))) := by
  have h1 : c + a ≠ 0 := by positivity
  have h2 : c + a * (q + 1) ≠ 0 := by positivity
  have h3 : c + a * t ≠ 0 := by positivity
  field_simp
  ring

/-- `μ = a c/(u₁ u₂)` with `a = q^(m-2)`, `c = theta q (m-2)`, `u₁ = c + a = theta q (m-1)`,
`u₂ = c + a(q+1) = theta q m`. -/
theorem hMu_eq (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hMu q m = (q : ℚ) ^ (m - 2) * (theta q (m - 2) : ℚ) /
      (((theta q (m - 2) : ℚ) + (q : ℚ) ^ (m - 2)) *
        ((theta q (m - 2) : ℚ) + (q : ℚ) ^ (m - 2) * ((q : ℚ) + 1))) := by
  have hq' : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have ha : (0 : ℚ) < (q : ℚ) ^ (m - 2) := by positivity
  have hc : (0 : ℚ) < (theta q (m - 2) : ℚ) := by
    exact_mod_cast theta_pos (q := q) (j := m - 2) (by omega)
  rw [hMu, ← hF_succ q m hm, ← hF_one q m hm]
  unfold hF
  rw [mul_one]
  exact hAux_mu _ _ _ ha hc hq'

/-- "0 < μ" (`f` is increasing: `ω'' > ω'`). -/
theorem hMu_pos (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) : 0 < hMu q m := by
  have hq' : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hc : (0 : ℚ) < (theta q (m - 2) : ℚ) := by
    exact_mod_cast theta_pos (q := q) (j := m - 2) (by omega)
  rw [hMu_eq q m hq hm]
  positivity

/-- "λ > 0" (`λ = f(1) - (f(q+1) - f(1))/q`; `f` is concave with `f(0) = 0`).  Explicitly, with
`a = q^(m-2)`, `c = theta q (m-2)`, `u₁ = c + a = theta q (m-1)`, `u₂ = c + a(q+1) = theta q m`:
`μ = c a/(u₁ u₂)` and `λ = a/u₁ - c a/(u₁ u₂) = a (u₂ - c)/(u₁ u₂) > 0`. -/
theorem hLam_pos (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) : 0 < hLam q m := by
  have hq' : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have ha : (0 : ℚ) < (q : ℚ) ^ (m - 2) := by positivity
  have hc : (0 : ℚ) < (theta q (m - 2) : ℚ) := by
    exact_mod_cast theta_pos (q := q) (j := m - 2) (by omega)
  rw [hLam, hMu_eq q m hq hm, ← hF_one q m hm]
  unfold hF
  rw [mul_one, hAux_lam _ _ _ ha hc hq']
  positivity

/-- "f(t) ≤ ω'·t for t ≥ 1 (because θ_(m-2+i) ≥ θ_(m-2))": the denominator
`theta q (m-2) + q^(m-2) t` is at least `theta q (m-1) = theta q (m-2) + q^(m-2)`. -/
theorem hF_le_om0 (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) (t : ℚ) (ht : 1 ≤ t) :
    hF q m t ≤ hOm0 q m * t := by
  have hq' : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have ha : (0 : ℚ) < (q : ℚ) ^ (m - 2) := by positivity
  have hc : (0 : ℚ) < (theta q (m - 2) : ℚ) := by
    exact_mod_cast theta_pos (q := q) (j := m - 2) (by omega)
  have ht0 : (0 : ℚ) < t := by linarith
  rw [← hF_one q m hm]
  unfold hF
  rw [mul_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha.le ht0.le) (mul_nonneg ha.le (sub_nonneg.mpr ht))]

/-- "f(t) ≤ λ + μ t for t = 1 and for all t ≥ q+1 (the line through (1, f(1)) and
(q+1, f(q+1)) lies above a concave function outside [1, q+1])".  Explicitly, with `a`, `c`, `u₁`,
`u₂` as in `hLam_pos` and `u = c + a t`: `λ + μ t - f(t) = c (u - u₁)(u - u₂)/(u u₁ u₂)`, which is
`0` at `t = 1` and `≥ 0` for `t ≥ q + 1` (`u ≥ u₂ ≥ u₁`). -/
theorem hF_le_chord (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) (t : ℚ)
    (ht : t = 1 ∨ (q : ℚ) + 1 ≤ t) : hF q m t ≤ hLam q m + hMu q m * t := by
  have hq' : (0 : ℚ) < (q : ℚ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have ha : (0 : ℚ) < (q : ℚ) ^ (m - 2) := by positivity
  have hc : (0 : ℚ) < (theta q (m - 2) : ℚ) := by
    exact_mod_cast theta_pos (q := q) (j := m - 2) (by omega)
  have ht0 : (0 : ℚ) ≤ t := by
    rcases ht with h | h <;> linarith
  rw [hLam, hMu_eq q m hq hm, ← hF_one q m hm]
  unfold hF
  rw [mul_one, ← sub_nonneg, hAux_chord _ _ _ _ ha hc hq' ht0]
  apply div_nonneg _ (by positivity)
  rcases ht with h | h
  · rw [h]
    simp
  · exact mul_nonneg (mul_nonneg hc.le (mul_nonneg ha.le (by linarith)))
      (mul_nonneg ha.le (by linarith))

/-- "the values t = θ_i are 1 or at least q+1" (or `0`, for `i = -1`, i.e. `j = m-2`). -/
theorem hTheta_trichotomy (q i : ℕ) :
    theta q i = 0 ∨ theta q i = 1 ∨ q + 1 ≤ theta q i := by
  rcases i with _ | _ | i
  · left
    simp
  · right
    left
    simp
  · right
    right
    have h := theta_mono q (show 2 ≤ i + 1 + 1 by omega)
    rwa [theta_two] at h

/-! ### The three pointwise bounds on ω_j -/

/-- `ω_j ≤ ω' θ_(j-m+1)` for `j ≥ m-2`. -/
theorem hOmega_le_om0 (q m j : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) (hj : m - 2 ≤ j) :
    hOmega q m j ≤ hOm0 q m * (theta q (j + 2 - m) : ℚ) := by
  rw [hOmega_eq_hF q m j hm hj]
  rcases Nat.eq_zero_or_pos (theta q (j + 2 - m)) with h | h
  · rw [h]
    simp [hF]
  · exact hF_le_om0 q m hq hm _ (by exact_mod_cast h)

/-- `ω_j ≤ λ + μ θ_(j-m+1)` for `j ≥ m-2`. -/
theorem hOmega_le_chord (q m j : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) (hj : m - 2 ≤ j) :
    hOmega q m j ≤ hLam q m + hMu q m * (theta q (j + 2 - m) : ℚ) := by
  rw [hOmega_eq_hF q m j hm hj]
  rcases hTheta_trichotomy q (j + 2 - m) with h | h | h
  · rw [h]
    have := hLam_pos q m hq hm
    simp [hF]
    exact this.le
  · rw [h]
    exact hF_le_chord q m hq hm _ (Or.inl (by simp))
  · exact hF_le_chord q m hq hm _ (Or.inr (by exact_mod_cast h))

/-- "ω_j < 1" (here: `ω_j ≤ 1`). -/
theorem hOmega_le_one (q m j : ℕ) : hOmega q m j ≤ 1 := by
  unfold hOmega
  have : (0 : ℚ) ≤ (theta q (m - 2) : ℚ) / (theta q j : ℚ) := by positivity
  linarith

/-! ### (L5) -/

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- **(L5)**, first bound: "M(x) ≤ ω' P(x)". -/
theorem hMsum_le_om0 (c : HConfig K V ι m) (P : Submodule K V) :
    hMsum c P ≤ hOm0 (Fintype.card K) m * (hPsum c P : ℚ) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [hPsum_eq, Int.cast_sum, Finset.mul_sum]
  unfold hMsum
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Int.cast_natCast]
  exact hOmega_le_om0 _ m _ hq c.hm (hInf_finrank_ge c p.1 p.2).1

/-- **(L5)**, second bound: "M(x) ≤ λ D_e + μ P(x)", with `D_e = d(d-1) = (X+1+e)(X+e)`. -/
theorem hMsum_le_chord (c : HConfig K V ι m) (P : Submodule K V) :
    hMsum c P ≤
      hLam (Fintype.card K) m *
          (((Fintype.card K : ℚ) ^ m + 1 + (hExc c P : ℚ)) *
            ((Fintype.card K : ℚ) ^ m + (hExc c P : ℚ))) +
        hMu (Fintype.card K) m * (hPsum c P : ℚ) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [← hPairs_card_rat, hPsum_eq, Int.cast_sum, Finset.mul_sum, ← nsmul_eq_mul',
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  unfold hMsum
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Int.cast_natCast]
  exact hOmega_le_chord _ m _ hq c.hm (hInf_finrank_ge c p.1 p.2).1

/-- **(L5)**, third bound: "ω_j < 1, hence M(x) ≤ D_e". -/
theorem hMsum_le_card (c : HConfig K V ι m) (P : Submodule K V) :
    hMsum c P ≤
      ((Fintype.card K : ℚ) ^ m + 1 + (hExc c P : ℚ)) *
        ((Fintype.card K : ℚ) ^ m + (hExc c P : ℚ)) := by
  rw [← hPairs_card_rat, ← nsmul_one, ← Finset.sum_const]
  unfold hMsum
  exact Finset.sum_le_sum fun p _ => hOmega_le_one _ _ _

end CqCover

#print axioms CqCover.hMsum_le_om0
#print axioms CqCover.hMsum_le_chord
#print axioms CqCover.hMsum_le_card
