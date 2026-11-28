/-
`Hm_all_m.md`, §3 "The three ranges": for every point x,  M(x) - e(x)^2 ≤ c·e(x)  with a constant
c depending on the range of e = e(x):

  e = 0                    M(x) - e^2 ≤ ω' P(x) = 0;
  (a)  1 ≤ e ≤ q-1         M(x) - e^2 ≤ ω' P ≤ e·A;
  (b)  e = q               M(x) - e^2 ≤ λ D_q + μ P_q - q^2 = e·B;
  (c)  e ≥ q+1             M(x) - e^2 ≤ D_e - e^2 ≤ e·C          (used for q ≥ 3);
  (c') e ≥ 4               M(x) - e^2 ≤ e·C_4                    (used for q = 2);
       e = 3, q = 2        M(x) - e^2 ≤ λ D_3 + μ P_3 - 9 = e·C_3.

The constants are `hConstA`, ..., `hConstC4` of `HSetup.lean`.  All statements hold for `3 ≤ m`
(no inequality between `R'` and `E'` is used here); they combine (L3) (`HLocal3.lean`), (L4)
(`HLocal4.lean`) and (L5) (`HLocal5.lean`) by arithmetic in `ℚ`.
(θ_(m-1), θ_m of the note are `theta q m`, `theta q (m+1)`.)
-/
import Mathlib
import CqCover.HSetup
import CqCover.HDegree
import CqCover.HLocal1
import CqCover.HLocal3
import CqCover.HLocal4
import CqCover.HLocal5

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- (L4) in `ℚ`, with a bound `Tb` for `T`:
`P(x) ≤ (e-1)(X+1+e) θ_(m-1) + (e+1) Tb`. -/
theorem hPsum_le_rat (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) (Tb : ℕ)
    (hT : hTcount c P ≤ Tb) :
    (hPsum c P : ℚ) ≤
      ((hExc c P : ℚ) - 1) * (((Fintype.card K : ℚ) ^ m + 1 + (hExc c P : ℚ)) *
          (theta (Fintype.card K) m : ℚ)) + ((hExc c P : ℚ) + 1) * (Tb : ℚ) := by
  have h := hPsum_le c P hP
  rw [hDeg_eq] at h
  have he := hExc_nonneg c P hP
  have hT' : (hTcount c P : ℤ) ≤ (Tb : ℤ) := by exact_mod_cast hT
  have h2 : hPsum c P ≤ (hExc c P - 1) * (((Fintype.card K : ℤ) ^ m + 1 + hExc c P) *
      (theta (Fintype.card K) m : ℤ)) + (hExc c P + 1) * (Tb : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hT' (by linarith : (0 : ℤ) ≤ hExc c P + 1)
    linarith
  have h3 : ((hPsum c P : ℤ) : ℚ) ≤ (((hExc c P - 1) * (((Fintype.card K : ℤ) ^ m + 1 + hExc c P) *
      (theta (Fintype.card K) m : ℤ)) + (hExc c P + 1) * (Tb : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast h2
  push_cast at h3
  exact h3

/-- The case `e = 0`: "For e = 0, M(x) - e^2 ≤ ω' P(x) = 0." -/
theorem hRange_zero (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (he : hExc c P = 0) : hMsum c P ≤ 0 := by
  have h := hMsum_le_om0 c P
  rw [hPsum_eq_zero c P hP he] at h
  simpa using h

/-- **Range (a)**: "1 ≤ e ≤ q-1.  Then q does not divide e, T ≤ θ_(m-1), and by (2)
P ≤ θ_(m-1)[(e-1)(X+1+e) + e + 1] = θ_(m-1)·e·(e + X + 1 - X/e).  The last factor increases with
e, so for e ≤ q-1 it is at most X(q-2)/(q-1) + q.  Hence M(x) - e^2 ≤ ω' P ≤ e·A."
(Algebra: `[X(q-2)/(q-1) + q] e - [(e-1)(X+1+e) + e + 1] = (q-1-e)(e + X/(q-1)) ≥ 0`.) -/
theorem hRange_a (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (he1 : 1 ≤ hExc c P) (he2 : hExc c P ≤ (Fintype.card K : ℤ) - 1) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤ hConstA (Fintype.card K) m * (hExc c P : ℚ) := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hnd : ¬ (Fintype.card K : ℤ) ∣ hExc c P := by
    intro h
    have := Int.le_of_dvd (by linarith) h
    linarith
  have hT := hTcount_le_of_not_dvd c P hP hnd
  have hPle := hPsum_le_rat c P hP _ hT
  have hM := hMsum_le_om0 c P
  have hom := hOm0_pos (Fintype.card K) m hq2 c.hm
  have he1' : (1 : ℚ) ≤ (hExc c P : ℚ) := by exact_mod_cast he1
  have he2' : (hExc c P : ℚ) ≤ (Fintype.card K : ℚ) - 1 := by
    have := (Int.cast_le (R := ℚ)).mpr he2
    push_cast at this
    exact this
  have hq1 : (0 : ℚ) < (Fintype.card K : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Fintype.card K : ℚ) := by exact_mod_cast hq2
    linarith
  have hX0 : (0 : ℚ) ≤ (Fintype.card K : ℚ) ^ m := by positivity
  have hθ0 : (0 : ℚ) ≤ (theta (Fintype.card K) m : ℚ) := by positivity
  unfold hConstA
  set q : ℚ := (Fintype.card K : ℚ) with hqdef
  set X : ℚ := q ^ m with hXdef
  set e : ℚ := (hExc c P : ℚ) with hedef
  set θ : ℚ := (theta (Fintype.card K) m : ℚ) with hθdef
  set Z : ℚ := X / (q - 1) with hZdef
  have hZ : (q - 1) * Z = X := by
    rw [hZdef]
    field_simp
  have hZ0 : 0 ≤ Z := div_nonneg hX0 hq1.le
  have hK : X * (q - 2) / (q - 1) = X - Z := by
    rw [hZdef]
    field_simp
    ring
  have key : (e - 1) * ((X + 1 + e) * θ) + (e + 1) * θ ≤ θ * ((X - Z + q) * e) := by
    have h1 : 0 ≤ (q - 1 - e) * (e + Z) := mul_nonneg (by linarith) (by linarith)
    have h2 : θ * ((X - Z + q) * e) - ((e - 1) * ((X + 1 + e) * θ) + (e + 1) * θ) =
        θ * ((q - 1 - e) * (e + Z)) := by
      linear_combination (-θ) * hZ
    have h3 : 0 ≤ θ * ((q - 1 - e) * (e + Z)) := mul_nonneg hθ0 h1
    linarith
  have h4 := mul_le_mul_of_nonneg_left (hPle.trans key) hom.le
  rw [hK]
  linarith [sq_nonneg e]

/-- **Range (b)**: "e = q.  Then T ≤ θ_m and P ≤ P_q := (q-1)(X+q+1) θ_(m-1) + (q+1) θ_m.  With
D_q = (X+q+1)(X+q):  M(x) - e^2 ≤ λ D_q + μ P_q - q^2 = e·B."  (Uses `μ > 0`.) -/
theorem hRange_b (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (he : hExc c P = (Fintype.card K : ℤ)) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤ hConstB (Fintype.card K) m * (hExc c P : ℚ) := by
  have hT := hTcount_le_of_eq c P hP he
  have hPle := hPsum_le_rat c P hP _ hT
  have hM := hMsum_le_chord c P
  have hmu := hMu_pos (Fintype.card K) m Fintype.one_lt_card c.hm
  have he' : (hExc c P : ℚ) = (Fintype.card K : ℚ) := by
    rw [he]
    simp
  rw [he'] at hPle hM ⊢
  have hq0 : (Fintype.card K : ℚ) ≠ 0 := by
    have : 0 < Fintype.card K := Fintype.card_pos
    positivity
  unfold hConstB
  rw [div_mul_cancel₀ _ hq0]
  have h4 := mul_le_mul_of_nonneg_left hPle hmu.le
  linarith

/-- **Range (c)**: "e ≥ q+1.  M(x) - e^2 ≤ D_e - e^2 = e·(2X + 1 + X(X+1)/e) ≤ e·C."
(The note uses this range for `q ≥ 3`; the bound itself holds for every `q`.) -/
theorem hRange_c (c : HConfig K V ι m) (P : Submodule K V)
    (he : (Fintype.card K : ℤ) + 1 ≤ hExc c P) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤ hConstC (Fintype.card K) m * (hExc c P : ℚ) := by
  have h := hMsum_le_card c P
  have he' : (Fintype.card K : ℚ) + 1 ≤ (hExc c P : ℚ) := by exact_mod_cast he
  have hq : (0 : ℚ) < (Fintype.card K : ℚ) + 1 := by positivity
  have hX : (0 : ℚ) ≤ (Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ m + 1) := by positivity
  have h2 : (Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ m + 1) ≤
      (Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ m + 1) / ((Fintype.card K : ℚ) + 1) *
        (hExc c P : ℚ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left he' hX
  unfold hConstC
  linarith

/-- **Range (c')**, first part: "For e ≥ 4: M(x) - e^2 ≤ e·C_4, C_4 := 2X + 1 + X(X+1)/4."
(The note uses it for `q = 2`; the bound itself holds for every `q`.) -/
theorem hRange_c4 (c : HConfig K V ι m) (P : Submodule K V) (he : 4 ≤ hExc c P) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤ hConstC4 (Fintype.card K) m * (hExc c P : ℚ) := by
  have h := hMsum_le_card c P
  have he' : (4 : ℚ) ≤ (hExc c P : ℚ) := by exact_mod_cast he
  have hX : (0 : ℚ) ≤ (Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ m + 1) := by positivity
  have h2 := mul_le_mul_of_nonneg_left he' hX
  unfold hConstC4
  linarith

/-- **Range (c')**, second part: "q = 2 ... For e = 3: q does not divide e, T ≤ θ_(m-1),
P ≤ P_3 := (2(X+4) + 4) θ_(m-1), D_3 = (X+4)(X+3), and
M(x) - e^2 ≤ λ D_3 + μ P_3 - 9 = e·C_3."  (Uses `μ > 0`.) -/
theorem hRange_c3 (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hq2 : Fintype.card K = 2) (he : hExc c P = 3) :
    hMsum c P - (hExc c P : ℚ) ^ 2 ≤ hConstC3 (Fintype.card K) m * (hExc c P : ℚ) := by
  have hnd : ¬ (Fintype.card K : ℤ) ∣ hExc c P := by
    rw [he, hq2]
    norm_num
  have hT := hTcount_le_of_not_dvd c P hP hnd
  have hPle := hPsum_le_rat c P hP _ hT
  have hM := hMsum_le_chord c P
  have hmu := hMu_pos (Fintype.card K) m Fintype.one_lt_card c.hm
  have he' : (hExc c P : ℚ) = 3 := by
    rw [he]
    norm_num
  rw [he'] at hPle hM ⊢
  unfold hConstC3
  rw [div_mul_cancel₀ _ (by norm_num : (3 : ℚ) ≠ 0)]
  have h4 := mul_le_mul_of_nonneg_left hPle hmu.le
  linarith

end CqCover

#print axioms CqCover.hRange_zero
#print axioms CqCover.hRange_a
#print axioms CqCover.hRange_b
#print axioms CqCover.hRange_c
#print axioms CqCover.hRange_c4
#print axioms CqCover.hRange_c3
