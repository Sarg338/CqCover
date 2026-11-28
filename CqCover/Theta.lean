/-
The numbers θ and the identities (I1), (I2), (I3) of `Cq_family_general_m.md`.

Index convention.  The note writes θ_i = (q^(i+1) - 1)/(q - 1) for the number of points of an
(i+1)-dimensional space, with θ_(-1) = 0.  Here `theta q j` is the number of points of a
`j`-dimensional space, so `theta q j = θ_(j-1)` and no negative index occurs:
`theta q 0 = 0`, `theta q 1 = 1`, `theta q 2 = q + 1`.
-/
import Mathlib

namespace CqCover

/-- `theta q j = 1 + q + ... + q^(j-1)`: the number of points of a `j`-dimensional space over a
field with `q` elements (`θ_(j-1)` in the note). -/
def theta (q j : ℕ) : ℕ := ∑ i ∈ Finset.range j, q ^ i

@[simp] theorem theta_zero (q : ℕ) : theta q 0 = 0 := by simp [theta]

@[simp] theorem theta_one (q : ℕ) : theta q 1 = 1 := by simp [theta]

theorem theta_two (q : ℕ) : theta q 2 = q + 1 := by
  simp [theta, Finset.sum_range_succ, add_comm]

theorem theta_succ (q j : ℕ) : theta q (j + 1) = theta q j + q ^ j := by
  simp [theta, Finset.sum_range_succ]

/-- (I1) of the note, `θ_(a+b+1) = θ_a + q^(a+1) θ_b`, in the present indexing. -/
theorem theta_add (q a b : ℕ) : theta q (a + b) = theta q a + q ^ a * theta q b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, theta_succ, ih, theta_succ]
    ring

/-- `theta q (j+1) = 1 + q * theta q j`. -/
theorem theta_succ' (q j : ℕ) : theta q (j + 1) = 1 + q * theta q j := by
  rw [add_comm j 1, theta_add]
  simp

/-- `(q - 1) θ + 1 = q^j`, without subtraction. -/
theorem theta_mul_pred (q j : ℕ) : q * theta q j + 1 = theta q j + q ^ j := by
  have h := theta_succ q j
  have h' := theta_succ' q j
  omega

/-- (I2) of the note, `θ_a^2 - θ_(a-1) θ_(a+1) = q^a`, in the present indexing and without
subtraction: `theta (a+1)^2 = theta a * theta (a+2) + q^a`. -/
theorem theta_sq (q a : ℕ) : theta q (a + 1) ^ 2 = theta q a * theta q (a + 2) + q ^ a := by
  have h1 := theta_succ q a
  have h2 := theta_succ q (a + 1)
  have h3 := theta_mul_pred q a
  rw [show a + 2 = a + 1 + 1 from rfl, h2, h1]
  have e : q ^ (a + 1) = q * q ^ a := by ring
  rw [e]
  nlinarith [h3, sq_nonneg (theta q a), mul_comm q (theta q a)]

/-- (I3) of the note, `θ_a θ_b - θ_(a-1) θ_(b+1) = θ_b - θ_(a-1)`, without subtraction. -/
theorem theta_cross (q a b : ℕ) :
    theta q (a + 1) * theta q (b + 1) + theta q a = theta q a * theta q (b + 2) + theta q (b + 1) := by
  have h1 := theta_succ' q a
  have h2 := theta_succ' q (b + 1)
  rw [show b + 2 = b + 1 + 1 from rfl, h2, h1]
  ring

theorem theta_pos {q j : ℕ} (hj : 0 < j) : 0 < theta q j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [theta_succ']
  omega

theorem theta_mono (q : ℕ) {a b : ℕ} (h : a ≤ b) : theta q a ≤ theta q b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [theta_add]
  exact Nat.le_add_right _ _

theorem theta_strictMono {q : ℕ} (hq : 0 < q) {a b : ℕ} (h : a < b) : theta q a < theta q b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show a + c + 1 = a + (c + 1) by ring, theta_add]
  have : 0 < q ^ a * theta q (c + 1) := Nat.mul_pos (pow_pos hq a) (theta_pos (Nat.succ_pos c))
  omega

end CqCover
