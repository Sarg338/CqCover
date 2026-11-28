/-
`Hm_all_m.md`, §2, local estimate (L3) "Span" and its "Use": the only place where a divisibility
statement in the style of Kiermaier-Kurz enters.  Only the statement proved in the note (by a
complement count) is formalized.  Stated in `V` (see the dictionary in `HSetup.lean`): an
`s`-space `Y` of `Q = V/x` is an `(s+1)`-dimensional subspace of `V` through `P`, so
"s ≤ 2m-3" reads `finrank K Y ≤ 2m-2` and `q^(2m-3-s)` reads `q^(2m-2 - finrank K Y)`.
Everything here holds for `3 ≤ m`.

  (L3)   If all points with ε > 0 lie in an s-space Y of Q with s ≤ 2m-3, then q^(2m-3-s)
         divides d - 1 = X + e.
  Use:   if q does not divide e, at most θ_(m-1) hyperplanes have τ = e + 1;
         if e = q, at most θ_m hyperplanes have τ = e + 1.
(θ_(m-1), θ_m of the note are `theta q m`, `theta q (m+1)`.)
-/
import Mathlib
import CqCover.HSetup
import CqCover.HDegree
import CqCover.HLocal1

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- "the span of the points with ε > 0" (as a subspace of `V` through `P`): the join of `P` and
of all lines through `P` with `ε > 0`.  It is `P` itself if there is no such line. -/
noncomputable def hSpanPos (c : HConfig K V ι m) (P : Submodule K V) : Submodule K V :=
  P ⊔ sSup {L | L ∈ linesIn P ⊤ ∧ 0 < hEps c L}

omit [Fintype ι] in
theorem hLe_hSpanPos [Fintype ι] (c : HConfig K V ι m) {P L : Submodule K V}
    (hL : L ∈ linesIn P ⊤) (hpos : 0 < hEps c L) : L ≤ hSpanPos c P := by
  have h1 : L ≤ sSup {L | L ∈ linesIn P ⊤ ∧ 0 < hEps c L} := le_sSup ⟨hL, hpos⟩
  exact h1.trans le_sup_right

/-- **(L3)** "Span.  If all points with ε > 0 lie in an s-space Y of Q with s ≤ 2m-3, then
q^(2m-3-s) divides d - 1."  (`d - 1 = X + e`.)

Proof of the note, in `V`: "let C be a complement of Y in Q.  Every point of C has ε = 0, so it
lies in exactly one W_i; thus the nonzero vectors of C are partitioned by the subspaces W_i ∩ C,
each of dimension at least (2m-3) + (3m-3-s) - (3m-3) = 2m-3-s =: c.  Counting vectors modulo q^c
gives -1 ≡ -d."  In `V`: take `C ≥ P` with `C ⊓ Y = P` and `C ⊔ Y = ⊤`; a line through `P` inside
`C` is not inside `Y`, so it has `ε = 0`, i.e. `deg c.B L = 1`; by `sum_deg_linesIn`,
`Σ_{i : P ≤ B i} theta q (dim (C ⊓ B i) - 1) = theta q (dim C - 1)` with all
`dim (C ⊓ B i) - 1 ≥ c := 2m-2 - dim Y` and `dim C - 1 ≥ c`; and
`theta q (c + a) = theta q c + q^c theta q a`, `theta q c ≡ 1 (mod q)` for `c ≥ 1`. -/
theorem hSpan_dvd (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (Y : Submodule K V) (hPY : P ≤ Y) (hY : finrank K Y ≤ 2 * m - 2)
    (hpos : ∀ L ∈ linesIn P ⊤, 0 < hEps c L → L ≤ Y) :
    (Fintype.card K : ℤ) ^ (2 * m - 2 - finrank K Y) ∣
      (Fintype.card K : ℤ) ^ m + hExc c P := by
  classical
  have hm := c.hm
  set q := Fintype.card K with hq
  set cx := 2 * m - 2 - finrank K Y with hcx
  -- a complement `C` of `Y` through `P`:  `C ⊓ Y = P`, `C ⊔ Y = ⊤`
  obtain ⟨Y', hY'⟩ := Submodule.exists_isCompl Y
  set C := P ⊔ Y' with hC
  have hPC : P ≤ C := le_sup_left
  have hCY : C ⊓ Y = P := by
    rw [hC, sup_inf_assoc_of_le Y' hPY, inf_comm, hY'.inf_eq_bot, sup_bot_eq]
  have hfC : finrank K C + finrank K Y = finrank K V + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C Y
    have hsup : C ⊔ Y = ⊤ := by
      apply eq_top_iff.mpr
      rw [← hY'.sup_eq_top]
      exact sup_le le_sup_right ((le_sup_right : Y' ≤ P ⊔ Y').trans le_sup_left)
    rw [hsup, hCY, finrank_top, hP] at h1
    omega
  -- a line through `P` inside `C` lies in exactly one block
  have hone : ∀ L ∈ linesIn P C, deg c.B L = 1 := by
    intro L hL
    obtain ⟨hL2, hPL, hLC⟩ := mem_linesIn.mp hL
    have h0 := hEps_nonneg c hL2
    have h1 : ¬ 0 < hEps c L := by
      intro hp
      have hLY := hpos L (mem_linesIn.mpr ⟨hL2, hPL, le_top⟩) hp
      have hLP : L ≤ P := by
        rw [← hCY]
        exact le_inf hLC hLY
      have := Submodule.finrank_mono hLP
      omega
    unfold hEps at h0 h1
    omega
  have hsum := sum_deg_linesIn c.B hP hPC
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
    card_linesIn hP hPC] at hsum
  -- every block through `P` meets `C` in dimension at least `cx + 1`
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => P ≤ c.B i),
      theta q (finrank K (C ⊓ c.B i : Submodule K V) - 1) =
        theta q cx + q ^ cx * theta q (finrank K (C ⊓ c.B i : Submodule K V) - 1 - cx) := by
    intro i _
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (c.B i)
    have h2 := (C ⊔ c.B i).finrank_le
    have h3 := c.dimB i
    have h4 := c.dimV
    rw [← theta_add]
    congr 1
    omega
  have h0 : theta q (finrank K C - 1) =
      theta q cx + q ^ cx * theta q (finrank K C - 1 - cx) := by
    rw [← theta_add]
    congr 1
    have := c.dimV
    omega
  rw [h0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← deg_eq_card, ← Finset.mul_sum] at hsum
  -- counting modulo `q ^ cx`
  have hz : ((deg c.B P : ℤ) - 1) * (theta q cx : ℤ) =
      (q : ℤ) ^ cx * ((theta q (finrank K C - 1 - cx) : ℤ) -
        ((∑ i ∈ Finset.univ.filter (fun i => P ≤ c.B i),
          theta q (finrank K (C ⊓ c.B i : Submodule K V) - 1 - cx) : ℕ) : ℤ)) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hsum
    push_cast at h
    push_cast
    linarith
  have hcop : IsCoprime ((q : ℤ) ^ cx) (theta q cx : ℤ) := by
    have h := theta_mul_pred q cx
    have h' : (q : ℤ) * (theta q cx : ℤ) + 1 = (theta q cx : ℤ) + (q : ℤ) ^ cx := by
      exact_mod_cast h
    exact ⟨1, 1 - (q : ℤ), by linear_combination (-1 : ℤ) * h'⟩
  have hdvd : (q : ℤ) ^ cx ∣ ((deg c.B P : ℤ) - 1) * (theta q cx : ℤ) := ⟨_, hz⟩
  have hfin := hcop.dvd_of_dvd_mul_right hdvd
  have he : (q : ℤ) ^ m + hExc c P = (deg c.B P : ℤ) - 1 := by
    unfold hExc
    ring
  rw [he]
  exact hfin

/-- (L3), Use: "(A hyperplane containing these points contains their span, and an s-space of Q
lies in θ_(3m-4-s) hyperplanes.)"  With (L1) (`hTau_eq_iff`): the hyperplanes through `P` with
`τ = e + 1` are exactly the hyperplanes of `V` containing `hSpanPos c P`. -/
theorem hTcount_eq (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    hTcount c P =
      theta (Fintype.card K) (finrank K V - finrank K (hSpanPos c P)) := by
  classical
  unfold hTcount
  have e : (hHyp P).filter (fun H => (hTau c P H : ℤ) = hExc c P + 1) =
      (hyperplanes K V).filter (fun H => hSpanPos c P ≤ H) := by
    ext H
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hH, hτ⟩
      refine ⟨mem_hyperplanes.mpr (hMem_hyp.mp hH).1,
        sup_le (hMem_hyp.mp hH).2 (sSup_le ?_)⟩
      rintro L ⟨hL, hpos⟩
      exact (hTau_eq_iff c P hP H hH).mp hτ L hL hpos
    · rintro ⟨hH, hle⟩
      have hH' : H ∈ hHyp P :=
        hMem_hyp.mpr ⟨mem_hyperplanes.mp hH, (le_sup_left : P ≤ hSpanPos c P).trans hle⟩
      refine ⟨hH', (hTau_eq_iff c P hP H hH').mpr fun L hL hpos => ?_⟩
      exact (hLe_hSpanPos c hL hpos).trans hle
  rw [e, card_hyperplanes_ge]

/-- (L3), Use, first case: "If q does not divide e, then q does not divide X + e, so s ≤ 2m-4 is
impossible; thus s ≥ 2m-3 and at most θ_(m-1) hyperplanes contain all points with ε > 0."
So `T ≤ theta q m`. -/
theorem hTcount_le_of_not_dvd (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (hndvd : ¬ (Fintype.card K : ℤ) ∣ hExc c P) :
    hTcount c P ≤ theta (Fintype.card K) m := by
  rw [hTcount_eq c P hP]
  apply theta_mono
  by_contra hlt
  have hm := c.hm
  have hV := c.dimV
  have hd := hSpan_dvd c P hP (hSpanPos c P) le_sup_left (by omega)
    (fun L hL hpos => hLe_hSpanPos c hL hpos)
  apply hndvd
  have h1 : (Fintype.card K : ℤ) ∣
      (Fintype.card K : ℤ) ^ (2 * m - 2 - finrank K (hSpanPos c P)) :=
    dvd_pow_self _ (by omega)
  have h2 : (Fintype.card K : ℤ) ∣ (Fintype.card K : ℤ) ^ m := dvd_pow_self _ (by omega)
  exact (dvd_add_right h2).mp (h1.trans hd)

/-- (L3), Use, second case: "If e = q, then q^2 does not divide X + q, so s ≤ 2m-5 is impossible;
thus s ≥ 2m-4 and at most θ_m hyperplanes do."  So `T ≤ theta q (m+1)`. -/
theorem hTcount_le_of_eq (c : HConfig K V ι m) (P : Submodule K V) (hP : finrank K P = 1)
    (he : hExc c P = (Fintype.card K : ℤ)) :
    hTcount c P ≤ theta (Fintype.card K) (m + 1) := by
  rw [hTcount_eq c P hP]
  apply theta_mono
  by_contra hlt
  have hm := c.hm
  have hV := c.dimV
  have hd := hSpan_dvd c P hP (hSpanPos c P) le_sup_left (by omega)
    (fun L hL hpos => hLe_hSpanPos c hL hpos)
  have h1 : (Fintype.card K : ℤ) ^ 2 ∣
      (Fintype.card K : ℤ) ^ (2 * m - 2 - finrank K (hSpanPos c P)) :=
    pow_dvd_pow _ (by omega)
  have h2 : (Fintype.card K : ℤ) ^ 2 ∣ (Fintype.card K : ℤ) ^ m := pow_dvd_pow _ (by omega)
  rw [he] at hd
  have h3 : (Fintype.card K : ℤ) ^ 2 ∣ (Fintype.card K : ℤ) := (dvd_add_right h2).mp (h1.trans hd)
  have hq : (2 : ℤ) ≤ (Fintype.card K : ℤ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K)
  have h4 := Int.le_of_dvd (by linarith) h3
  nlinarith

end CqCover

#print axioms CqCover.hSpan_dvd
#print axioms CqCover.hTcount_eq
#print axioms CqCover.hTcount_le_of_not_dvd
#print axioms CqCover.hTcount_le_of_eq
