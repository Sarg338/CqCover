/-
Helper lemmas for Lemma 5 of `Cq_family_general_m.md` (§5).

Setting: a point `P` inside an `m`-space `A` that lies in at least `q^m` (indexed) blocks.

  * `l5_delta c A L = ε(L) - (q^m - 1)·[L ≤ A]`: the note's `δ` (it is `≥ 0` on lines);
  * `l5_sum_delta`: the sum of `δ` over the lines through `P` inside `W`;
  * `l5_hyps P A`: the hyperplanes through `P` that do not contain `A`, with their number
    (`l5_card_hyps`) and a lower bound for the number of them through a line (`l5_card_hyps_line`);
  * `l5_double_count`: exchange of summation between hyperplanes and lines through `P`;
  * the arithmetic of the two stages of the proof, with `m = 3 + r`
    (`l5_stage1`, `l5_tot`, `l5_hyp`, `l5_tau_zero`, `l5_final`).

Index dictionary for `m = 3 + r` (`theta q j` is the note's θ_(j-1)):
  θ_(m-4) = `theta q r`,  θ_(m-3) = `theta q (1+r)`,  θ_(m-2) = `theta q (2+r)`,
  θ_(2m-4) = `theta q (3+2r)`,  θ_(2m-3) = `theta q (4+2r)`,
  hyperplanes through `A`, a line, a point: `theta q (5+2r)`, `theta q (6+3r)`, `theta q (7+3r)`.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Lemma3Aux
import CqCover.Lemma4

open Module

namespace CqCover

/-! ### Arithmetic -/

/-- `θ < q^j` for `q ≥ 2`. -/
theorem l5_theta_lt_pow (q j : ℕ) (hq : 2 ≤ q) : theta q j < q ^ j := by
  have h := theta_mul_pred q j
  have h2 : 2 * theta q j ≤ q * theta q j := Nat.mul_le_mul_right _ hq
  omega

/-- The common identity behind `l5_stage1` and `l5_tot`:
`q^m θ_(m-3) + q θ_(2m-3) - θ_(2m-3) - q^m θ_(m-2) + 1 = 0`. -/
theorem l5_core (q r : ℕ) :
    (q : ℤ) ^ (3 + r) * (theta q (1 + r) : ℤ) + (q : ℤ) * (theta q (4 + 2 * r) : ℤ) -
      (theta q (4 + 2 * r) : ℤ) - (q : ℤ) ^ (3 + r) * (theta q (2 + r) : ℤ) + 1 = 0 := by
  have hA : (theta q (2 + r) : ℤ) = (theta q (1 + r) : ℤ) + (q : ℤ) ^ (1 + r) := by
    have h := theta_succ q (1 + r)
    rw [show 1 + r + 1 = 2 + r by omega] at h
    exact_mod_cast h
  have hB : (q : ℤ) * (theta q (4 + 2 * r) : ℤ) + 1 =
      (theta q (4 + 2 * r) : ℤ) + (q : ℤ) ^ (4 + 2 * r) := by
    exact_mod_cast theta_mul_pred q (4 + 2 * r)
  have hpow : (q : ℤ) ^ (4 + 2 * r) = (q : ℤ) ^ (3 + r) * (q : ℤ) ^ (1 + r) := by
    rw [← pow_add]
    congr 1
    omega
  linear_combination hB + hpow - (q : ℤ) ^ (3 + r) * hA

/-- Stage 1 of Lemma 5: if the total of `δ` is non-negative, then `e ≥ q - 1`. -/
theorem l5_stage1 (q r : ℕ) (e : ℤ)
    (h : 0 ≤ (q : ℤ) ^ (3 + r) * (theta q (1 + r) : ℤ) + e * (theta q (4 + 2 * r) : ℤ) -
      ((q : ℤ) ^ (3 + r) - 1) * (theta q (2 + r) : ℤ)) : (q : ℤ) - 1 ≤ e := by
  by_contra hcon
  have hcon' : e ≤ (q : ℤ) - 2 := by omega
  have hmono : (theta q (2 + r) : ℤ) ≤ (theta q (4 + 2 * r) : ℤ) := by
    exact_mod_cast theta_mono q (by omega : 2 + r ≤ 4 + 2 * r)
  have hpos : (0 : ℤ) ≤ (theta q (4 + 2 * r) : ℤ) := Int.natCast_nonneg _
  have hmul : e * (theta q (4 + 2 * r) : ℤ) ≤ ((q : ℤ) - 2) * (theta q (4 + 2 * r) : ℤ) :=
    mul_le_mul_of_nonneg_right hcon' hpos
  have hcore := l5_core q r
  linarith

/-- The total of `δ` when `e = q - 1`: `δ_tot = θ_(m-2) - 1`. -/
theorem l5_tot (q r : ℕ) :
    (q : ℤ) ^ (3 + r) * (theta q (1 + r) : ℤ) + ((q : ℤ) - 1) * (theta q (4 + 2 * r) : ℤ) -
      ((q : ℤ) ^ (3 + r) - 1) * (theta q (2 + r) : ℤ) = (theta q (2 + r) : ℤ) - 1 := by
  linear_combination l5_core q r

/-- `δ(K)` for a hyperplane `K` not containing `π`, when `e = q - 1`:
`δ(K) = θ_(m-3) - 1 + τ q^(2m-3)`. -/
theorem l5_hyp (q r : ℕ) (τ : ℤ) :
    (q : ℤ) ^ (3 + r) * (theta q r : ℤ) + ((q : ℤ) - 1) * (theta q (3 + 2 * r) : ℤ) +
      τ * (q : ℤ) ^ (3 + 2 * r) - ((q : ℤ) ^ (3 + r) - 1) * (theta q (1 + r) : ℤ) =
      (theta q (1 + r) : ℤ) - 1 + τ * (q : ℤ) ^ (3 + 2 * r) := by
  have hA : (theta q (1 + r) : ℤ) = (theta q r : ℤ) + (q : ℤ) ^ r := by
    have h := theta_succ q r
    rw [show r + 1 = 1 + r by omega] at h
    exact_mod_cast h
  have hB : (q : ℤ) * (theta q (3 + 2 * r) : ℤ) + 1 =
      (theta q (3 + 2 * r) : ℤ) + (q : ℤ) ^ (3 + 2 * r) := by
    exact_mod_cast theta_mul_pred q (3 + 2 * r)
  have hpow : (q : ℤ) ^ (3 + 2 * r) = (q : ℤ) ^ (3 + r) * (q : ℤ) ^ r := by
    rw [← pow_add]
    congr 1
    omega
  linear_combination hB + hpow - (q : ℤ) ^ (3 + r) * hA

/-- `δ(K) ≤ δ_tot < q^(2m-3)` forces `τ = 0`, i.e. `δ(K) = θ_(m-3) - 1`. -/
theorem l5_tau_zero (q r : ℕ) (hq : 2 ≤ q) (τ : ℕ)
    (h : (theta q (1 + r) : ℤ) - 1 + (τ : ℤ) * (q : ℤ) ^ (3 + 2 * r) ≤ (theta q (2 + r) : ℤ) - 1) :
    (theta q (1 + r) : ℤ) - 1 + (τ : ℤ) * (q : ℤ) ^ (3 + 2 * r) ≤ (theta q (1 + r) : ℤ) - 1 := by
  rcases Nat.eq_zero_or_pos τ with h0 | h0
  · subst h0
    simp
  · exfalso
    have h1 : theta q (2 + r) < q ^ (3 + 2 * r) :=
      lt_of_lt_of_le (l5_theta_lt_pow q _ hq) (Nat.pow_le_pow_right (by omega) (by omega))
    have h1' : (theta q (2 + r) : ℤ) < (q : ℤ) ^ (3 + 2 * r) := by exact_mod_cast h1
    have h2 : (q : ℤ) ^ (3 + 2 * r) ≤ (τ : ℤ) * (q : ℤ) ^ (3 + 2 * r) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast h0)
    have h3 : (0 : ℤ) ≤ (theta q (1 + r) : ℤ) := Int.natCast_nonneg _
    linarith

/-- The final contradiction of Lemma 5: with `δ_tot = θ_(m-2) - 1`, at least
`θ(6+3r) - θ(5+2r)` of the hyperplanes through each line and `θ(7+3r) - θ(5+2r)` hyperplanes in
all, each with `δ(K) ≤ θ_(m-3) - 1`. -/
theorem l5_final (q r : ℕ) (hq : 2 ≤ q) :
    ¬ (((theta q (6 + 3 * r) : ℤ) - (theta q (5 + 2 * r) : ℤ)) * ((theta q (2 + r) : ℤ) - 1) ≤
      ((theta q (7 + 3 * r) : ℤ) - (theta q (5 + 2 * r) : ℤ)) * ((theta q (1 + r) : ℤ) - 1)) := by
  intro h
  have h6 : (theta q (6 + 3 * r) : ℤ) =
      (theta q (5 + 2 * r) : ℤ) + (q : ℤ) ^ (5 + 2 * r) * (theta q (1 + r) : ℤ) := by
    have h' := theta_add q (5 + 2 * r) (1 + r)
    rw [show 5 + 2 * r + (1 + r) = 6 + 3 * r by omega] at h'
    exact_mod_cast h'
  have h7 : (theta q (7 + 3 * r) : ℤ) =
      (theta q (5 + 2 * r) : ℤ) + (q : ℤ) ^ (5 + 2 * r) * (theta q (2 + r) : ℤ) := by
    have h' := theta_add q (5 + 2 * r) (2 + r)
    rw [show 5 + 2 * r + (2 + r) = 7 + 3 * r by omega] at h'
    exact_mod_cast h'
  have hA : (theta q (2 + r) : ℤ) = (theta q (1 + r) : ℤ) + (q : ℤ) ^ (1 + r) := by
    have h' := theta_succ q (1 + r)
    rw [show 1 + r + 1 = 2 + r by omega] at h'
    exact_mod_cast h'
  have hqpos : (0 : ℤ) < (q : ℤ) := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hZ : (0 : ℤ) < (q : ℤ) ^ (5 + 2 * r) * (q : ℤ) ^ (1 + r) :=
    mul_pos (pow_pos hqpos _) (pow_pos hqpos _)
  rw [h6, h7, hA] at h
  nlinarith [hZ, h]

/-! ### The function `δ` -/

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

omit [Module.Finite K V] in
/-- `ε ≥ 0` on lines: every line lies in a block. -/
theorem l5_eps_nonneg (c : Config K V ι m) (L : Submodule K V) (hL : finrank K L = 2) :
    0 ≤ eps c L := by
  obtain ⟨i, hi⟩ := c.cover L hL
  have hpos : 0 < deg c.B L := by
    unfold deg
    have : Nonempty {i : ι // L ≤ c.B i} := ⟨⟨i, hi⟩⟩
    exact Nat.card_pos
  unfold eps
  omega

omit [Module.Finite K V] in
/-- A subspace of `A` lies in every (indexed) block that contains `A`. -/
theorem l5_eps_ge (c : Config K V ι m) {A L : Submodule K V} (hLA : L ≤ A) :
    (Nat.card {i : ι // A ≤ c.B i} : ℤ) - 1 ≤ eps c L := by
  have hle : Nat.card {i : ι // A ≤ c.B i} ≤ deg c.B L := by
    unfold deg
    exact Nat.card_le_card_of_injective
      (fun i : {i : ι // A ≤ c.B i} => (⟨i.1, hLA.trans i.2⟩ : {i : ι // L ≤ c.B i}))
      (fun i j h => by
        have h2 := congrArg Subtype.val h
        exact Subtype.ext h2)
  unfold eps
  omega

open Classical in
/-- The note's `δ = ε - (q^m - 1)·1_π`, on the lines of `V`: `ε(L) - (q^m - 1)` if `L ≤ A` and
`ε(L)` otherwise. -/
noncomputable def l5_delta (c : Config K V ι m) (A L : Submodule K V) : ℤ :=
  eps c L - (if L ≤ A then (Fintype.card K : ℤ) ^ m - 1 else 0)

omit [Module.Finite K V] in
/-- `δ ≥ 0` on lines, if `A` lies in at least `q^m` indexed blocks. -/
theorem l5_delta_nonneg (c : Config K V ι m) (A : Submodule K V)
    (hmany : Fintype.card K ^ m ≤ Nat.card {i : ι // A ≤ c.B i}) (L : Submodule K V)
    (hL : finrank K L = 2) : 0 ≤ l5_delta c A L := by
  unfold l5_delta
  split_ifs with h
  · have h1 := l5_eps_ge c h
    have h2 : (Fintype.card K : ℤ) ^ m ≤ (Nat.card {i : ι // A ≤ c.B i} : ℤ) := by
      exact_mod_cast hmany
    linarith
  · have h1 := l5_eps_nonneg c L hL
    linarith

/-- The sum of `δ` over the lines through `P` inside `W`. -/
theorem l5_sum_delta (c : Config K V ι m) (A : Submodule K V) {P W : Submodule K V}
    (hP : finrank K P = 1) (hW : P ≤ W) (hA : P ≤ A) :
    ∑ L ∈ linesIn P W, l5_delta c A L =
      ∑ L ∈ linesIn P W, eps c L - ((Fintype.card K : ℤ) ^ m - 1) *
        (theta (Fintype.card K) (finrank K (W ⊓ A : Submodule K V) - 1) : ℤ) := by
  classical
  simp only [l5_delta]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_linesIn_filter_le hP hW hA, nsmul_eq_mul]
  ring

/-! ### Hyperplanes through `P` not containing `A` -/

open Classical in
/-- The hyperplanes through `P` that do not contain `A`. -/
noncomputable def l5_hyps (P A : Submodule K V) : Finset (Submodule K V) :=
  (hyperplanes K V).filter (fun H => P ≤ H ∧ ¬ A ≤ H)

theorem l5_mem_hyps {P A H : Submodule K V} :
    H ∈ l5_hyps P A ↔ finrank K H + 1 = finrank K V ∧ P ≤ H ∧ ¬ A ≤ H := by
  simp [l5_hyps, mem_hyperplanes]

/-- The number of hyperplanes through `P` not containing `A`, for `P ≤ A`. -/
theorem l5_card_hyps {P A : Submodule K V} (hPA : P ≤ A) :
    (l5_hyps P A).card + theta (Fintype.card K) (finrank K V - finrank K A) =
      theta (Fintype.card K) (finrank K V - finrank K P) := by
  classical
  have h1 : l5_hyps P A =
      ((hyperplanes K V).filter (fun H => P ≤ H)).filter (fun H => ¬ A ≤ H) := by
    ext H
    simp [l5_hyps, and_assoc]
  have h2 : (hyperplanes K V).filter (fun H => A ≤ H) =
      ((hyperplanes K V).filter (fun H => P ≤ H)).filter (fun H => A ≤ H) := by
    ext H
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, hA⟩
      exact ⟨⟨h, hPA.trans hA⟩, hA⟩
    · rintro ⟨⟨h, _⟩, hA⟩
      exact ⟨h, hA⟩
  rw [← card_hyperplanes_ge A, ← card_hyperplanes_ge P, h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not _

open Classical in
/-- Every line `L` through `P` lies in at least `θ(n - 2) - θ(n - dim A)` of the hyperplanes
through `P` that do not contain `A`. -/
theorem l5_card_hyps_line {P A L : Submodule K V} (hPL : P ≤ L) :
    theta (Fintype.card K) (finrank K V - finrank K L) ≤
      ((l5_hyps P A).filter (fun H => L ≤ H)).card +
        theta (Fintype.card K) (finrank K V - finrank K A) := by
  classical
  rw [← card_hyperplanes_ge A, ← card_hyperplanes_ge L]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_union, l5_hyps] at hH ⊢
  by_cases hA : A ≤ H
  · exact Or.inr ⟨hH.1, hA⟩
  · exact Or.inl ⟨⟨hH.1, hPL.trans hH.2, hA⟩, hH.2⟩

open Classical in
/-- Exchange of summation: a sum over the lines through `P` inside the members of a set `𝓗` of
subspaces counts each line through `P` once for every member of `𝓗` containing it. -/
theorem l5_double_count (P : Submodule K V) (𝓗 : Finset (Submodule K V))
    (f : Submodule K V → ℤ) :
    ∑ H ∈ 𝓗, ∑ L ∈ linesIn P H, f L =
      ∑ L ∈ linesIn P ⊤, ((𝓗.filter (fun H => L ≤ H)).card : ℤ) * f L := by
  classical
  rw [Finset.sum_comm' (s' := fun L => 𝓗.filter (fun H => L ≤ H)) (t' := linesIn P ⊤)]
  · refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro H L
    simp only [Finset.mem_filter, mem_linesIn]
    constructor
    · rintro ⟨hH, h2, hPL, hLH⟩
      exact ⟨⟨hH, hLH⟩, h2, hPL, le_top⟩
    · rintro ⟨⟨hH, hLH⟩, h2, hPL, _⟩
      exact ⟨hH, h2, hPL, hLH⟩

end CqCover
