/-
Abstract counting lemmas for Theorem A (Part A of `C2_8_5_2_equals_79.md`): no linear algebra.

  * `ta_sum_mu`, `ta_sum_mu_pairs`: the two double counts (incidences; ordered pairs of different
    blocks through a common element);
  * `ta_sum_class`, `ta_card_class`: a sum over a set whose members fall into three classes;
  * `ta_sum_dominant`: a term that is at least the whole sum is the whole sum;
  * `ta_convex`: the convexity bound of Lemma A3, Case 2;
  * `ta_sum_sub_one`: `Σ μ = Σ (μ - 1) + (number of terms)` when all `μ ≥ 1`.
-/
import Mathlib

namespace CqCover

open Finset

section TAComb

variable {α β γ : Type*}

open Classical in
/-- Double count of incidences between a set `S` of blocks and a set `𝓛`. -/
theorem ta_sum_mu (S : Finset β) (𝓛 : Finset α) (r : β → α → Prop) :
    ∑ L ∈ 𝓛, (S.filter (fun B => r B L)).card = ∑ B ∈ S, (𝓛.filter (fun L => r B L)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝓛) (t := S) (r := fun L B => r B L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  exact h

open Classical in
/-- Double count of triples (`L`, `B`, `B'`) with `B ≠ B'` both incident with `L`. -/
theorem ta_sum_mu_pairs (S : Finset β) (𝓛 : Finset α) (r : β → α → Prop) :
    ∑ L ∈ 𝓛, (S.filter (fun B => r B L)).card * ((S.filter (fun B => r B L)).card - 1) =
      ∑ p ∈ S.offDiag, (𝓛.filter (fun L => r p.1 L ∧ r p.2 L)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝓛) (t := S.offDiag) (r := fun L (p : β × β) => r p.1 L ∧ r p.2 L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun L _ => ?_
  have e : S.offDiag.filter (fun p : β × β => r p.1 L ∧ r p.2 L) =
      (S.filter (fun i => r i L)).offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    tauto
  rw [e, Finset.offDiag_card, Nat.mul_sub_one]

/-- A sum of `g (c p)` over a set whose members have class `c p ∈ {1, 2, 3}`. -/
theorem ta_sum_class (T : Finset γ) (c : γ → ℕ) (hc : ∀ p ∈ T, c p = 1 ∨ c p = 2 ∨ c p = 3)
    (g : ℕ → ℕ) :
    ∑ p ∈ T, g (c p) = g 1 * (T.filter (fun p => c p = 1)).card +
      g 2 * (T.filter (fun p => c p = 2)).card + g 3 * (T.filter (fun p => c p = 3)).card := by
  have h : ∀ p ∈ T, g (c p) = (if c p = 1 then g 1 else 0) + (if c p = 2 then g 2 else 0) +
      (if c p = 3 then g 3 else 0) := by
    intro p hp
    rcases hc p hp with h | h | h <;> simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  ring

/-- The three classes exhaust the set. -/
theorem ta_card_class (T : Finset γ) (c : γ → ℕ) (hc : ∀ p ∈ T, c p = 1 ∨ c p = 2 ∨ c p = 3) :
    (T.filter (fun p => c p = 1)).card + (T.filter (fun p => c p = 2)).card +
      (T.filter (fun p => c p = 3)).card = T.card := by
  have h := ta_sum_class T c hc (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, one_mul] at h
  exact h.symm

/-- A term that is at least the whole sum equals it, and all other terms vanish. -/
theorem ta_sum_dominant (𝓛 : Finset α) (f : α → ℕ) (c : ℕ) (hs : ∑ L ∈ 𝓛, f L = c) {L0 : α}
    (h0 : L0 ∈ 𝓛) (hc : c ≤ f L0) : f L0 = c ∧ ∀ L ∈ 𝓛, L ≠ L0 → f L = 0 := by
  classical
  have h := Finset.add_sum_erase 𝓛 f h0
  have hz : ∑ L ∈ 𝓛.erase L0, f L = 0 := by omega
  refine ⟨by omega, fun L hL hne => ?_⟩
  exact Finset.sum_eq_zero_iff.mp hz L (Finset.mem_erase.mpr ⟨hne, hL⟩)

/-- `Σ μ = Σ (μ - 1) + (number of terms)` when every `μ ≥ 1`. -/
theorem ta_sum_sub_one (𝓛 : Finset α) (μ : α → ℕ) (h1 : ∀ L ∈ 𝓛, 1 ≤ μ L) :
    ∑ L ∈ 𝓛, μ L = ∑ L ∈ 𝓛, (μ L - 1) + 𝓛.card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun L hL => by have := h1 L hL; omega

/-- Convexity bound of Lemma A3, Case 2: if `0 ≤ t ≤ 9` and `Σ t = 14` then
`Σ t (t + 1) ≤ 9 · 10 + 5 · 6 = 120`. -/
theorem ta_convex (𝓛 : Finset α) (t : α → ℕ) (h9 : ∀ L ∈ 𝓛, t L ≤ 9)
    (hs : ∑ L ∈ 𝓛, t L = 14) : ∑ L ∈ 𝓛, t L * (t L + 1) ≤ 120 := by
  classical
  by_cases h5 : ∀ L ∈ 𝓛, t L ≤ 5
  · calc ∑ L ∈ 𝓛, t L * (t L + 1) ≤ ∑ L ∈ 𝓛, t L * 6 :=
          Finset.sum_le_sum fun L hL => Nat.mul_le_mul_left _ (by have := h5 L hL; omega)
      _ = 14 * 6 := by rw [← Finset.sum_mul, hs]
      _ ≤ 120 := by norm_num
  · push Not at h5
    obtain ⟨L1, hL1, h6⟩ := h5
    have hsplit := Finset.add_sum_erase 𝓛 t hL1
    have hsplit2 : t L1 * (t L1 + 1) + ∑ L ∈ 𝓛.erase L1, t L * (t L + 1) =
        ∑ L ∈ 𝓛, t L * (t L + 1) := Finset.add_sum_erase 𝓛 (fun L => t L * (t L + 1)) hL1
    have h91 := h9 L1 hL1
    have hle : ∀ L ∈ 𝓛.erase L1, t L ≤ ∑ L ∈ 𝓛.erase L1, t L := fun L hL =>
      Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hL
    have hrest : ∑ L ∈ 𝓛.erase L1, t L * (t L + 1) ≤
        (∑ L ∈ 𝓛.erase L1, t L) * (∑ L ∈ 𝓛.erase L1, t L + 1) := by
      calc ∑ L ∈ 𝓛.erase L1, t L * (t L + 1)
          ≤ ∑ L ∈ 𝓛.erase L1, t L * (∑ L ∈ 𝓛.erase L1, t L + 1) :=
            Finset.sum_le_sum fun L hL => Nat.mul_le_mul_left _ (by have := hle L hL; omega)
        _ = (∑ L ∈ 𝓛.erase L1, t L) * (∑ L ∈ 𝓛.erase L1, t L + 1) := by rw [← Finset.sum_mul]
    have key : ∀ a b : ℕ, 6 ≤ a → a ≤ 9 → a + b = 14 → a * (a + 1) + b * (b + 1) ≤ 120 := by
      intro a b h1 h2 h3
      obtain rfl : b = 14 - a := by omega
      interval_cases a <;> norm_num
    have hk := key (t L1) (∑ L ∈ 𝓛.erase L1, t L) (by omega) h91 (by omega)
    linarith

end TAComb

end CqCover
