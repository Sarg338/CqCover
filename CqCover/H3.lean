/-
The hypothesis (H_3) for every field with at least three elements:
C_q(7,4,2) ≥ q^6 + 2 q^3 + q^2 + 1  (q ≥ 3).

Sources: `dim7_H_all_q.md` (q ≥ 4, by hand) and Part 2 of `Cq_8_5_2_general.md` (q = 3, where the
notes rely on an exact computation).  Here both are obtained from the pair count of `Hm_all_m.md`
as formalized in the files `H*.lean`, whose geometric part holds for m ≥ 3.
(The case q = 2 is `TheoremA.lean`.)

* q ≥ 4: the three ranges (a), (b), (c) of `Hm_all_m.md` with the constants A, B, C; the
  inequalities `A·E' < R'`, `B·E' < R'`, `C·E' < R'` at X = q^3 are polynomial inequalities in q
  (`H3Aux.lean`), so `hConfig_false_of_ineq` applies.
* q = 3 (X = 27, E' = 1076, R' = 259016, R'/E' ≈ 240.72): `C = 244` is too large, so the range
  e ≥ q+1 = 4 is split.  With the constant 240 (`240·E' = 258240 < R'`):
    e = 0          M ≤ 0;
    e = 1, 2       M - e^2 ≤ A·e,   A = 1287/8 = 160.875          (range (a));
    e = 3          M - e^2 ≤ B·e,   B = 5985/26 ≈ 230.19          (range (b));
    e = 4          3 ∤ 4, so T ≤ θ_2 = 13, P ≤ 3·32·13 + 5·13 = 1313, D_4 = 32·31 = 992 and
                   M ≤ λ D_4 + μ P ≤ (9/13)·992 + (3/52)·1313 = 38819/52 + 16 ≈ 762.52,
                   so M - 16 ≤ 746.52 ≤ 960 = 240·4  (per unit of e: 38819/208 ≈ 186.63);
    e ≥ 5          M ≤ D_e = (28+e)(27+e), M - e^2 ≤ 55 e + 756 ≤ 240 e  (756 ≤ 185 e).
  No computer maximisation is used.
-/
import Mathlib
import CqCover.Spec
import CqCover.HMain
import CqCover.H3Aux

open Module

namespace CqCover

section Local

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι]

/-- (L5) with (L4) and (L3) for a point whose excess is not divisible by `q` (any `m ≥ 3`):
`M ≤ λ D_e + μ [(e-1)(X+1+e) θ_(m-1) + (e+1) θ_(m-1)]`.  (This is the bound used for `e = 3`,
`q = 2` in `hRange_c3`, for a general `e`.) -/
theorem h3_chord_of_not_dvd {m : ℕ} (c : HConfig K V ι m) (P : Submodule K V)
    (hP : finrank K P = 1) (hnd : ¬ (Fintype.card K : ℤ) ∣ hExc c P) :
    hMsum c P ≤
      hLam (Fintype.card K) m *
          (((Fintype.card K : ℚ) ^ m + 1 + (hExc c P : ℚ)) *
            ((Fintype.card K : ℚ) ^ m + (hExc c P : ℚ))) +
        hMu (Fintype.card K) m *
          (((hExc c P : ℚ) - 1) * (((Fintype.card K : ℚ) ^ m + 1 + (hExc c P : ℚ)) *
            (theta (Fintype.card K) m : ℚ)) +
              ((hExc c P : ℚ) + 1) * (theta (Fintype.card K) m : ℚ)) := by
  have hT := hTcount_le_of_not_dvd c P hP hnd
  have hPle := hPsum_le_rat c P hP _ hT
  have hM := hMsum_le_chord c P
  have hmu := hMu_pos (Fintype.card K) m Fintype.one_lt_card c.hm
  have h4 := mul_le_mul_of_nonneg_left hPle hmu.le
  linarith

/-- No configuration at `m = 3` when `q ≥ 4`: the ranges (a), (b), (c) of `Hm_all_m.md` with the
inequalities of `H3Aux.lean`. -/
theorem h3_config_false_of_four_le (c : HConfig K V ι 3) (hq : 4 ≤ Fintype.card K) : False :=
  hConfig_false_of_ineq c (h3_ineq_A _ hq) (h3_ineq_B _ hq) (fun _ => h3_ineq_C _ hq)
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))

/-- The local bound for `q = 3`, `m = 3`: `M(x) - e(x)^2 ≤ 240·e(x)` for every point. -/
theorem h3_local_three (c : HConfig K V ι 3) (hq3 : Fintype.card K = 3) (P : Submodule K V)
    (hP : finrank K P = 1) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤ 240 * (hExc c P : ℚ) := by
  have he := hExc_nonneg c P hP
  have he' : (0 : ℚ) ≤ (hExc c P : ℚ) := by exact_mod_cast he
  have hqz : (Fintype.card K : ℤ) = 3 := by exact_mod_cast hq3
  by_cases h0 : hExc c P = 0
  · -- e = 0
    have h := hRange_zero c P hP h0
    rw [h0]
    norm_num
    exact h
  by_cases h2 : hExc c P ≤ 2
  · -- e = 1, 2: range (a), A = 1287/8
    have h := hRange_a c P hP (by omega) (by omega)
    rw [hq3, h3_constA_three] at h
    linarith
  by_cases h3 : hExc c P = 3
  · -- e = 3: range (b), B = 5985/26
    have h := hRange_b c P hP (by omega)
    rw [hq3, h3_constB_three] at h
    linarith
  by_cases h4 : hExc c P = 4
  · -- e = 4: 3 does not divide 4, chord bound with T ≤ θ_2 = 13
    have hnd : ¬ (Fintype.card K : ℤ) ∣ hExc c P := by
      rw [h4, hqz]
      norm_num
    have h := h3_chord_of_not_dvd c P hP hnd
    have e4 : (hExc c P : ℚ) = 4 := by
      rw [h4]
      norm_num
    rw [hq3, h3_Lam_three, h3_Mu_three, h3_theta_three_three, e4] at h
    rw [e4]
    norm_num at h ⊢
    linarith
  · -- e ≥ 5: M ≤ D_e = (28 + e)(27 + e)
    have h := hMsum_le_card c P
    have e5 : (5 : ℚ) ≤ (hExc c P : ℚ) := by
      have : (5 : ℤ) ≤ hExc c P := by omega
      exact_mod_cast this
    rw [hq3] at h
    norm_num at h
    nlinarith

/-- No configuration at `m = 3` when `q = 3`: `R' ≤ 240·E' = 258240 < 259016 = R'`. -/
theorem h3_config_false_three (c : HConfig K V ι 3) (hq3 : Fintype.card K = 3) : False := by
  have hle := hRp_le_of_local c 240 (fun P hP => h3_local_three c hq3 P (mem_points.mp hP))
  rw [hq3, h3_Rp_three, h3_Ep_three] at hle
  norm_num at hle

end Local

/-- (H_3) for `q ≥ 3`. -/
theorem hypothesisH_three_of_three_le (K : Type) [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) : HypothesisH K 3 := by
  refine hypothesisH_of_no_config K 3 (le_refl 3) (fun ι _ c => ?_)
  rcases Nat.lt_or_ge (Fintype.card K) 4 with h | h
  · exact h3_config_false_three c (by omega)
  · exact h3_config_false_of_four_le c h

end CqCover

#print axioms CqCover.hypothesisH_three_of_three_le
