/-
`Hm_all_m.md`, §2, local estimate (L4) "Bound on P":

    P(x) ≤ (e-1) d θ_(m-1) + (e+1) T,                                                  (2)

where T is the number of hyperplanes with τ = e + 1; "in particular P(x) = 0 if e = 0".
(θ_(m-1) of the note is `theta q m`.)  Everything here holds for `3 ≤ m`.
-/
import Mathlib
import CqCover.HSetup
import CqCover.HDegree
import CqCover.HLocal1

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

omit [Module.Finite K V] in
/-- `P(x) ≥ 0`. -/
theorem hPsum_nonneg [Module.Finite K V] (c : HConfig K V ι m) (P : Submodule K V) :
    0 ≤ hPsum c P := by
  unfold hPsum
  refine Finset.sum_nonneg fun H _ => ?_
  rcases Nat.eq_zero_or_pos (hTau c P H) with h | h
  · rw [h]
    simp
  · have h1 : (1 : ℤ) ≤ (hTau c P H : ℤ) := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

/-- **(L4)**, the bound (2): "For these [the hyperplanes with τ = e+1]
τ(τ-1) = (e-1)τ + (e+1); for all others 0 ≤ τ ≤ e and τ(τ-1) ≤ (e-1)τ.  With (L2):
P(x) ≤ (e-1) d θ_(m-1) + (e+1) T." -/
theorem hPsum_le (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    hPsum c P ≤ (hExc c P - 1) * ((deg c.B P : ℤ) * (theta (Fintype.card K) m : ℤ)) +
      (hExc c P + 1) * (hTcount c P : ℤ) := by
  classical
  have hterm : ∀ H ∈ hHyp P, (hTau c P H : ℤ) * ((hTau c P H : ℤ) - 1) ≤
      (hExc c P - 1) * (hTau c P H : ℤ) +
        (if (hTau c P H : ℤ) = hExc c P + 1 then hExc c P + 1 else 0) := by
    intro H hH
    have h1 := hTau_le c P hP H hH
    have h0 : (0 : ℤ) ≤ (hTau c P H : ℤ) := by positivity
    split_ifs with h
    · rw [h]
      apply le_of_eq
      ring
    · have h2 : (hTau c P H : ℤ) ≤ hExc c P := by omega
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]
  unfold hPsum
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hTau_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  unfold hTcount
  ring

/-- (L4): "In particular P(x) = 0 if e = 0 (then τ ≤ 1 for all K)." -/
theorem hPsum_eq_zero (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (he : hExc c P = 0) : hPsum c P = 0 := by
  unfold hPsum
  refine Finset.sum_eq_zero fun H hH => ?_
  have h1 := hTau_le c P hP H hH
  rw [he] at h1
  have h2 : hTau c P H = 0 ∨ hTau c P H = 1 := by omega
  rcases h2 with h | h <;> rw [h] <;> simp

end CqCover

#print axioms CqCover.hPsum_nonneg
#print axioms CqCover.hPsum_le
#print axioms CqCover.hPsum_eq_zero
