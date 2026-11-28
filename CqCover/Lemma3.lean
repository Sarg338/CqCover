/-
Lemma 3 of `Cq_family_general_m.md` (§3, Counting), parts (a)-(e), as identities in `ℤ`.
Index shift: the note's θ_(m-1), θ_(m-2) are `theta q m`, `theta q (m-1)` here.

(a) Σ_H u_H = (q^2+q-1) θ_(m-1) + 1.
(b) For every point x: Σ_{H ∋ x} u_H = (q^2+q-1) θ_(m-2) + 1 + q^(m-1) e(x).
    (The consequence e(x) ≤ q^2+q-1 needs Lemma 2 and is in `Lemma3b.lean`.)
(c) For every block B: e(B) = e_0 + q^(m-1) m_B, where e_0 := q^2 θ_(m-2) - 1.
(d) For every (m-1)-space Z: m_Z = q (q + 1 + e(Z)).
(e) If x is light and B_1, ..., B_(d_0) are the blocks through x, then Σ_i m_{B_i} = m_{Z(x)}.
-/
import Mathlib
import CqCover.Part1Defs
import CqCover.Lemma3Aux

open Module

namespace CqCover

variable {K : Type*} [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [Module.Finite K V] {ι : Type*} [Fintype ι] {m : ℕ}

/-- Lemma 3(a): the sum of `u_H` over all hyperplanes. -/
theorem mOf_bot (c : Config K V ι m) :
    mOf c ⊥ = ((Fintype.card K : ℤ) ^ 2 + (Fintype.card K : ℤ) - 1) *
      (theta (Fintype.card K) m : ℤ) + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [mOf_eq]
  set q := Fintype.card K with hq
  have hd : ∀ i, finrank K V - finrank K (⊥ ⊔ c.B i : Submodule K V) = 3 + r := by
    intro i
    rw [bot_sup_eq, c.dimB, c.dimV]
    omega
  simp only [hd]
  rw [Finset.sum_const, Finset.card_univ, finrank_bot, c.dimV,
    show 3 * (3 + r) - 1 - 0 = 8 + 3 * r by omega, nsmul_eq_mul]
  have hb := c.card
  rw [bStar, ← hq] at hb
  have hb' : (Fintype.card ι : ℤ) =
      (q : ℤ) ^ (2 * (3 + r)) + (q : ℤ) ^ (3 + r) + (q : ℤ) ^ 2 + q := by
    have : Fintype.card ι = q ^ (2 * (3 + r)) + q ^ (3 + r) + q ^ 2 + q := by omega
    rw [this]
    push_cast
    ring
  have h1 := theta_succ' q (8 + 3 * r)
  have h2 := theta_add q (2 * (3 + r)) (3 + r)
  have h3 := theta_add q (3 + r) (3 + r)
  rw [show 2 * (3 + r) + (3 + r) = 8 + 3 * r + 1 by omega] at h2
  rw [show 3 + r + (3 + r) = 2 * (3 + r) by omega] at h3
  zify at h1 h2 h3
  rw [hb']
  linear_combination h1 - h2 - h3

/-- Lemma 3(b): the sum of `u_H` over the hyperplanes through a point. -/
theorem mOf_point (c : Config K V ι m) (P : Submodule K V) (hP : finrank K P = 1) :
    mOf c P = ((Fintype.card K : ℤ) ^ 2 + (Fintype.card K : ℤ) - 1) *
      (theta (Fintype.card K) (m - 1) : ℤ) + 1 + (Fintype.card K : ℤ) ^ (m - 1) * exc c P := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [mOf_eq, exc, deg_eq_card, show 3 + r - 1 = 2 + r by omega]
  set q := Fintype.card K with hq
  have hd : ∀ i, (theta q (finrank K V - finrank K (P ⊔ c.B i : Submodule K V)) : ℤ) =
      (theta q (2 + r) : ℤ) + if P ≤ c.B i then (q : ℤ) ^ (2 + r) else 0 := by
    intro i
    by_cases h : P ≤ c.B i
    · simp only [h, ↓reduceIte]
      rw [sup_eq_right.mpr h, c.dimB, c.dimV,
        show 3 * (3 + r) - 1 - (2 * (3 + r) - 1) = 2 + r + 1 by omega, theta_succ]
      push_cast
      ring
    · simp only [h, ↓reduceIte, add_zero]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (c.B i)
      have h2 : finrank K (P ⊓ c.B i : Submodule K V) < finrank K P :=
        Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne inf_le_left (fun e => h (inf_eq_left.mp e)))
      rw [c.dimB, hP] at h1
      rw [c.dimV,
        show 3 * (3 + r) - 1 - finrank K (P ⊔ c.B i : Submodule K V) = 2 + r by omega]
  simp only [hd]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, hP,
    c.dimV, Finset.card_univ, show 3 * (3 + r) - 1 - 1 = 7 + 3 * r by omega, nsmul_eq_mul,
    nsmul_eq_mul]
  have hb := c.card
  rw [bStar, ← hq] at hb
  have hb' : (Fintype.card ι : ℤ) =
      (q : ℤ) ^ (2 * (3 + r)) + (q : ℤ) ^ (3 + r) + (q : ℤ) ^ 2 + q := by
    have : Fintype.card ι = q ^ (2 * (3 + r)) + q ^ (3 + r) + q ^ 2 + q := by omega
    rw [this]
    push_cast
    ring
  have h1 := theta_succ' q (7 + 3 * r)
  have h2 := theta_add q (2 * (3 + r)) (2 + r)
  have h3 := theta_add q (3 + r) (3 + r)
  have h4 := theta_succ q (2 + r)
  rw [show 2 * (3 + r) + (2 + r) = 7 + 3 * r + 1 by omega] at h2
  rw [show 3 + r + (3 + r) = 2 * (3 + r) by omega] at h3
  rw [show 2 + r + 1 = 3 + r by omega] at h4
  zify at h1 h2 h3 h4
  rw [hb']
  linear_combination h1 - h2 - h3 - ((q : ℤ) ^ (3 + r) + 1) * h4

/-- Lemma 3(c): `e(B) = e_0 + q^(m-1) m_B` with `e_0 = q^2 θ_(m-2) - 1`. -/
theorem excOn_block (c : Config K V ι m) (i : ι) :
    excOn c (c.B i) = (Fintype.card K : ℤ) ^ 2 * (theta (Fintype.card K) (m - 1) : ℤ) - 1 +
      (Fintype.card K : ℤ) ^ (m - 1) * mOf c (c.B i) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [excOn_eq, mOf_eq, show 3 + r - 1 = 2 + r by omega]
  set q := Fintype.card K with hq
  have hd : ∀ j, (theta q (finrank K (c.B i ⊓ c.B j : Submodule K V)) : ℤ) =
      (theta q (2 + r) : ℤ) + (q : ℤ) ^ (2 + r) *
        (theta q (finrank K V - finrank K (c.B i ⊔ c.B j : Submodule K V)) : ℤ) := by
    intro j
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (c.B i) (c.B j)
    have h2 := (c.B i ⊔ c.B j).finrank_le
    rw [c.dimB, c.dimB] at h1
    rw [c.dimV] at h2 ⊢
    have h3 := theta_add q (2 + r)
      (3 * (3 + r) - 1 - finrank K (c.B i ⊔ c.B j : Submodule K V))
    rw [show 2 + r + (3 * (3 + r) - 1 - finrank K (c.B i ⊔ c.B j : Submodule K V)) =
      finrank K (c.B i ⊓ c.B j : Submodule K V) by omega] at h3
    rw [h3]
    push_cast
    ring
  simp only [hd]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, c.dimB,
    nsmul_eq_mul]
  generalize (∑ j : ι, (theta q (finrank K V - finrank K (c.B i ⊔ c.B j : Submodule K V)) : ℤ))
    = S
  rw [c.dimV, show 3 * (3 + r) - 1 - (2 * (3 + r) - 1) = 3 + r by omega,
    show 2 * (3 + r) - 1 = 3 + r + (2 + r) by omega]
  have hb := c.card
  rw [bStar, ← hq] at hb
  have hb' : (Fintype.card ι : ℤ) =
      (q : ℤ) ^ (2 * (3 + r)) + (q : ℤ) ^ (3 + r) + (q : ℤ) ^ 2 + q := by
    have : Fintype.card ι = q ^ (2 * (3 + r)) + q ^ (3 + r) + q ^ 2 + q := by omega
    rw [this]
    push_cast
    ring
  have h5 := theta_add q (3 + r) (2 + r)
  have h6 := theta_succ' q (2 + r)
  rw [show 2 + r + 1 = 3 + r by omega] at h6
  have hA : (q : ℤ) ^ (2 * (3 + r)) = ((q : ℤ) ^ (3 + r)) ^ 2 := by ring
  have hQ : (q : ℤ) ^ (3 + r) = (q : ℤ) ^ (2 + r) * q := by ring
  zify at h5 h6
  rw [hb']
  linear_combination -((q : ℤ) ^ (3 + r) + 1) * h5 + (theta q (2 + r) : ℤ) * hA -
    (theta q (3 + r) : ℤ) * hQ - h6

/-- Lemma 3(d): `m_Z = q (q + 1 + e(Z))` for every `(m-1)`-dimensional subspace `Z`. -/
theorem mOf_small (c : Config K V ι m) (Z : Submodule K V) (hZ : finrank K Z = m - 1) :
    mOf c Z = (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) + 1 + excOn c Z) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  have e : 3 + r - 1 = 2 + r := by omega
  rw [e] at hZ
  have hsum := sum_mOf_points c Z
  rw [hZ, show 2 + r - 1 = 1 + r by omega, mOf_bot c] at hsum
  have hpt : ∑ P ∈ (points K V).filter (fun P => P ≤ Z), mOf c P =
      (theta (Fintype.card K) (2 + r) : ℤ) * (((Fintype.card K : ℤ) ^ 2 + (Fintype.card K : ℤ) - 1) *
        (theta (Fintype.card K) (2 + r) : ℤ) + 1) + (Fintype.card K : ℤ) ^ (2 + r) * excOn c Z := by
    rw [Finset.sum_congr rfl (fun P hP =>
      mOf_point c P (mem_points.mp (Finset.mem_filter.mp hP).1))]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_points_le, hZ, ← Finset.mul_sum,
      nsmul_eq_mul, e, excOn]
  have H := hsum.symm.trans hpt
  set q := Fintype.card K with hq
  have hq0 : 0 < q := Fintype.card_pos
  have h7 := theta_succ q (1 + r)
  have h8 := theta_sq q (1 + r)
  rw [show 1 + r + 1 = 2 + r by omega] at h7 h8
  rw [show 1 + r + 2 = 3 + r by omega] at h8
  zify at h7 h8
  have hQ : (q : ℤ) ^ (2 + r) = (q : ℤ) ^ (1 + r) * q := by ring
  have hw : ((q : ℤ) ^ (1 + r)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0.ne')
  refine mul_left_cancel₀ hw ?_
  linear_combination H - (mOf c Z - 1) * h7 + ((q : ℤ) ^ 2 + q - 1) * h8 - excOn c Z * hQ

open Classical in
/-- Lemma 3(e): if the blocks through a subspace `Z` of dimension `m-1` are `q^m + 1` in number
and any two of them with different indices span `V`, then the sum of `m_B` over these blocks is
`m_Z`.  (By (1b) this applies to `Z = Z(x)` for a light point `x`.) -/
theorem sum_mOf_blocks (c : Config K V ι m) (Z : Submodule K V) (hZ : finrank K Z = m - 1)
    (hcard : Nat.card {i : ι // Z ≤ c.B i} = Fintype.card K ^ m + 1)
    (hspan : ∀ i j : ι, i ≠ j → Z ≤ c.B i → Z ≤ c.B j → c.B i ⊔ c.B j = ⊤) :
    (∑ i ∈ (Finset.univ : Finset ι), if Z ≤ c.B i then mOf c (c.B i) else 0) = mOf c Z := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c.hm
  rw [← Finset.sum_filter]
  set q := Fintype.card K with hq
  set I := (Finset.univ : Finset ι).filter (fun i => Z ≤ c.B i) with hI
  set 𝓗 := (hyperplanes K V).filter (fun H => Z ≤ H) with h𝓗
  have hIcard : I.card = q ^ (3 + r) + 1 := by
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- exchange of summation
  have hex : ∑ i ∈ I, mOf c (c.B i) =
      ∑ H ∈ 𝓗, ((I.filter (fun i => c.B i ≤ H)).card : ℤ) * uOf c H := by
    simp only [mOf]
    rw [Finset.sum_comm' (s' := fun H => I.filter (fun i => c.B i ≤ H)) (t' := 𝓗)]
    · refine Finset.sum_congr rfl fun H _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro i H
      simp only [Finset.mem_filter, hI, h𝓗, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hH, hle⟩
        exact ⟨⟨hi, hle⟩, hH, hi.trans hle⟩
      · rintro ⟨⟨hi, hle⟩, hH, _⟩
        exact ⟨hi, hH, hle⟩
  -- a hyperplane contains at most one of the blocks through `Z`
  have hle1 : ∀ H ∈ 𝓗, (I.filter (fun i => c.B i ≤ H)).card ≤ 1 := by
    intro H hH
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨haI, haH⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hbH⟩ := Finset.mem_filter.mp hb
    have htop := hspan a b hab (Finset.mem_filter.mp haI).2 (Finset.mem_filter.mp hbI).2
    have hHtop : H = ⊤ := top_le_iff.mp (htop ▸ sup_le haH hbH)
    have hHh := mem_hyperplanes.mp (Finset.mem_filter.mp hH).1
    rw [hHtop, finrank_top] at hHh
    omega
  -- the incidences are as many as the hyperplanes through `Z`
  have hsumcard : ∑ H ∈ 𝓗, (I.filter (fun i => c.B i ≤ H)).card = ∑ _H ∈ 𝓗, 1 := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := 𝓗) (t := I) (r := fun H i => c.B i ≤ H)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h]
    have hN : ∀ i ∈ I, (𝓗.filter (fun H => c.B i ≤ H)).card = theta q (3 + r) := by
      intro i hi
      have hZi : Z ≤ c.B i := (Finset.mem_filter.mp hi).2
      rw [h𝓗, Finset.filter_filter]
      simp only [← sup_le_iff, sup_eq_right.mpr hZi]
      rw [card_hyperplanes_ge, c.dimB, c.dimV]
      congr 1
      omega
    rw [Finset.sum_congr rfl hN, Finset.sum_const, hIcard, Finset.sum_const, h𝓗,
      card_hyperplanes_ge, hZ, c.dimV, smul_eq_mul, smul_eq_mul, mul_one]
    have h3 := theta_add q (3 + r) (3 + r)
    rw [show 3 * (3 + r) - 1 - (3 + r - 1) = 3 + r + (3 + r) by omega, h3]
    ring
  have heq := (Finset.sum_eq_sum_iff_of_le hle1).mp hsumcard
  rw [hex, mOf]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [heq H hH]
  simp

end CqCover

#print axioms CqCover.mOf_bot
#print axioms CqCover.mOf_point
#print axioms CqCover.excOn_block
#print axioms CqCover.mOf_small
#print axioms CqCover.sum_mOf_blocks
