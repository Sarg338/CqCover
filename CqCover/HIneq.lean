/-
The certified inequalities of `Hm_all_m.md`, §3, in the form consumed by the final assembly.

`HCert.lean` proves the five inequalities for rational functions `hCf…` of two rational variables
`q`, `X` (for `q ≥ 2`, resp. `q ≥ 3`, `q = 2`, and `X ≥ q^4`).  This file connects them with the
constants of `HSetup.lean`, which are defined with `theta`:

2. The closed forms: for natural `q ≥ 2`, `m ≥ 3` and `X = q^m`, the constants of `HSetup.lean`
   are the values of those rational functions (`hTheta_closed…`, `hEp_closed`, `hRp_closed`,
   `hOm0_closed`, …, `hConstC3_closed`).  This is the note's
   "th(m-1) = (X-1)/(q-1), th(m) = (qX-1)/(q-1), th(m-2) = (X-q)/(q(q-1)), …,
   ω' = X(q-1)/(q(X-q)), ω'' = X(q^2-1)/(q^2(X-1))".  These hold for `m = 3` as well.
3. The inequalities for the constants of `HSetup.lean`: `hIneq_A`, `hIneq_B`, `hIneq_C`,
   `hIneq_C4`, `hIneq_C3`, for `m ≥ 4`.  This is where `X = q^m ≥ q^4` is used; it is the only
   place in the proof of Theorem H that needs `m ≥ 4`.
-/
import Mathlib
import CqCover.HSetup
import CqCover.HCert

namespace CqCover

/-! ### 2. Closed forms (`q ≥ 2`, `m ≥ 3`, `X = q^m`) -/

/-- `theta q j = (q^j - 1)/(q - 1)`. -/
theorem hTheta_closed (q j : ℕ) (hq : 2 ≤ q) :
    (theta q j : ℚ) = ((q : ℚ) ^ j - 1) / ((q : ℚ) - 1) := by
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h := theta_mul_pred q j
  have h' : (q : ℚ) * (theta q j : ℚ) + 1 = (theta q j : ℚ) + (q : ℚ) ^ j := by exact_mod_cast h
  rw [eq_div_iff (by linarith)]
  linarith

theorem hTheta_closed_m2 (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    (theta q (m - 2) : ℚ) = hCfThM2 q ((q : ℚ) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  rw [hTheta_closed q _ hq, hCfThM2, show 3 + k - 2 = k + 1 by omega,
    show (q : ℚ) ^ (3 + k) = (q : ℚ) ^ (k + 1) * (q : ℚ) ^ 2 by ring]
  field_simp

theorem hTheta_closed_m1 (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    (theta q (m - 1) : ℚ) = hCfThM1 q ((q : ℚ) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  rw [hTheta_closed q _ hq, hCfThM1, show 3 + k - 1 = k + 2 by omega,
    show (q : ℚ) ^ (3 + k) = (q : ℚ) ^ (k + 2) * (q : ℚ) by ring]
  field_simp

theorem hTheta_closed_m (q m : ℕ) (hq : 2 ≤ q) :
    (theta q m : ℚ) = hCfThM q ((q : ℚ) ^ m) := by
  rw [hTheta_closed q _ hq, hCfThM]

theorem hTheta_closed_m1' (q m : ℕ) (hq : 2 ≤ q) :
    (theta q (m + 1) : ℚ) = hCfThM1' q ((q : ℚ) ^ m) := by
  rw [hTheta_closed q _ hq, hCfThM1', pow_succ, mul_comm]

theorem hTheta_closed_2m (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    (theta q (2 * m - 2) : ℚ) = hCfTh2M q ((q : ℚ) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  rw [hTheta_closed q _ hq, hCfTh2M, show 2 * (3 + k) - 2 = 2 * k + 4 by omega,
    show ((q : ℚ) ^ (3 + k)) ^ 2 = (q : ℚ) ^ (2 * k + 4) * (q : ℚ) ^ 2 by ring]
  field_simp

theorem hTheta_closed_3m (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    (theta q (3 * m - 2) : ℚ) = hCfTh3M q ((q : ℚ) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  rw [hTheta_closed q _ hq, hCfTh3M, show 3 * (3 + k) - 2 = 3 * k + 7 by omega,
    show ((q : ℚ) ^ (3 + k)) ^ 3 = (q : ℚ) ^ (3 * k + 7) * (q : ℚ) ^ 2 by ring]
  field_simp

theorem hBlocks_closed (q m : ℕ) : (hBlocks q m : ℚ) = hCfb q ((q : ℚ) ^ m) := by
  unfold hBlocks hCfb
  push_cast
  ring

theorem hEp_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hEp q m = hCfE q ((q : ℚ) ^ m) := by
  rw [hEp, hCfE, hTheta_closed_2m q m hq hm]

theorem hRp_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hRp q m = hCfR q ((q : ℚ) ^ m) := by
  rw [hRp, hCfR, hTheta_closed_3m q m hq hm, hTheta_closed_m2 q m hq hm, hEp_closed q m hq hm,
    hBlocks_closed]

/-- "ω' = X(q-1)/(q(X-q))". -/
theorem hOm0_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hOm0 q m = hCfOm0 q ((q : ℚ) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  have hk : (1 : ℚ) ≤ (q : ℚ) ^ (k + 1) := one_le_pow₀ (by linarith)
  have h2 : (q : ℚ) ^ (k + 1) * (q : ℚ) - 1 ≠ 0 := by nlinarith
  rw [hOm0, hTheta_closed q _ hq, hCfOm0, show 3 + k - 2 = k + 1 by omega,
    show 3 + k - 1 = k + 2 by omega,
    show (q : ℚ) ^ (3 + k) = (q : ℚ) ^ (k + 1) * (q : ℚ) ^ 2 by ring,
    show (q : ℚ) ^ (k + 2) = (q : ℚ) ^ (k + 1) * (q : ℚ) by ring,
    show (q : ℚ) ^ (k + 1) * (q : ℚ) ^ 2 - (q : ℚ) =
      (q : ℚ) * ((q : ℚ) ^ (k + 1) * (q : ℚ) - 1) by ring]
  field_simp

/-- "ω'' = X(q^2-1)/(q^2(X-1))". -/
theorem hOm1_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hOm1 q m = hCfOm1 q ((q : ℚ) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq' : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℚ) ≠ 0 := by linarith
  have hk : (1 : ℚ) ≤ (q : ℚ) ^ (k + 1) := one_le_pow₀ (by linarith)
  have h2 : (q : ℚ) ^ (k + 1) * (q : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hOm1, hTheta_closed q _ hq, hCfOm1, show 3 + k - 2 = k + 1 by omega,
    show (q : ℚ) ^ (3 + k) = (q : ℚ) ^ (k + 1) * (q : ℚ) ^ 2 by ring]
  field_simp
  ring

theorem hMu_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hMu q m = hCfMu q ((q : ℚ) ^ m) := by
  rw [hMu, hCfMu, hOm0_closed q m hq hm, hOm1_closed q m hq hm]

theorem hLam_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hLam q m = hCfLam q ((q : ℚ) ^ m) := by
  rw [hLam, hCfLam, hOm0_closed q m hq hm, hMu_closed q m hq hm]

theorem hConstA_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hConstA q m = hCfA q ((q : ℚ) ^ m) := by
  rw [hConstA, hCfA, hOm0_closed q m hq hm, hTheta_closed_m q m hq]

theorem hConstB_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hConstB q m = hCfB q ((q : ℚ) ^ m) := by
  rw [hConstB, hCfB, hLam_closed q m hq hm, hMu_closed q m hq hm, hTheta_closed_m q m hq,
    hTheta_closed_m1' q m hq]

theorem hConstC_closed (q m : ℕ) : hConstC q m = hCfC q ((q : ℚ) ^ m) := rfl

theorem hConstC4_closed (q m : ℕ) : hConstC4 q m = hCfC4 ((q : ℚ) ^ m) := rfl

theorem hConstC3_closed (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) :
    hConstC3 q m = hCfC3 q ((q : ℚ) ^ m) := by
  rw [hConstC3, hCfC3, hLam_closed q m hq hm, hMu_closed q m hq hm, hTheta_closed_m q m hq]

/-! ### 3. The inequalities in the form used by the final assembly (`m ≥ 4`) -/

theorem hPow_ge (q m : ℕ) (hq : 2 ≤ q) (hm : 4 ≤ m) : ((q : ℚ)) ^ 4 ≤ (q : ℚ) ^ m :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hm

/-- `A·E' < R'` for `q ≥ 2`, `m ≥ 4`. -/
theorem hIneq_A (q m : ℕ) (hq : 2 ≤ q) (hm : 4 ≤ m) : hConstA q m * hEp q m < hRp q m := by
  rw [hConstA_closed q m hq (by omega), hEp_closed q m hq (by omega),
    hRp_closed q m hq (by omega)]
  exact hCf_ineq_A _ _ (by exact_mod_cast hq) (hPow_ge q m hq hm)

/-- `B·E' < R'` for `q ≥ 2`, `m ≥ 4`. -/
theorem hIneq_B (q m : ℕ) (hq : 2 ≤ q) (hm : 4 ≤ m) : hConstB q m * hEp q m < hRp q m := by
  rw [hConstB_closed q m hq (by omega), hEp_closed q m hq (by omega),
    hRp_closed q m hq (by omega)]
  exact hCf_ineq_B _ _ (by exact_mod_cast hq) (hPow_ge q m hq hm)

/-- `C·E' < R'` for `q ≥ 3`, `m ≥ 4`. -/
theorem hIneq_C (q m : ℕ) (hq : 3 ≤ q) (hm : 4 ≤ m) : hConstC q m * hEp q m < hRp q m := by
  rw [hConstC_closed q m, hEp_closed q m (by omega) (by omega),
    hRp_closed q m (by omega) (by omega)]
  exact hCf_ineq_C _ _ (by exact_mod_cast hq) (hPow_ge q m (by omega) hm)

/-- `C_4·E' < R'` for `q = 2`, `m ≥ 4`. -/
theorem hIneq_C4 (q m : ℕ) (hq : q = 2) (hm : 4 ≤ m) : hConstC4 q m * hEp q m < hRp q m := by
  subst hq
  rw [hConstC4_closed 2 m, hEp_closed 2 m le_rfl (by omega), hRp_closed 2 m le_rfl (by omega)]
  have h := hPow_ge 2 m le_rfl hm
  push_cast at h ⊢
  exact hCf_ineq_C4 _ (by linarith)

/-- `C_3·E' < R'` for `q = 2`, `m ≥ 4`. -/
theorem hIneq_C3 (q m : ℕ) (hq : q = 2) (hm : 4 ≤ m) : hConstC3 q m * hEp q m < hRp q m := by
  subst hq
  rw [hConstC3_closed 2 m le_rfl (by omega), hEp_closed 2 m le_rfl (by omega),
    hRp_closed 2 m le_rfl (by omega)]
  have h := hPow_ge 2 m le_rfl hm
  push_cast at h ⊢
  exact hCf_ineq_C3 _ (by linarith)

end CqCover

#print axioms CqCover.hRp_closed
#print axioms CqCover.hConstA_closed
#print axioms CqCover.hConstB_closed
#print axioms CqCover.hConstC3_closed
#print axioms CqCover.hIneq_A
