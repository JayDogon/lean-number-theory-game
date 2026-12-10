import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # `NTGame.Lib.CastOrder`: casts between `ℕ` and `ℤ`, and small order facts.

Support module, proof-checked, imported by the worlds that need it. Every fact here is a
*Library* card: the player sees its statement and uses it; none of them is a level's
conclusion.
-/

namespace NTGame

/-- Divisibility of naturals is the same as divisibility of their integer casts. -/
theorem natCast_dvd_natCast_iff (a b : ℕ) : (a : ℤ) ∣ (b : ℤ) ↔ a ∣ b :=
  Int.natCast_dvd_natCast

/-- The integer cast of a product is the product of the casts. -/
theorem natCast_mul_eq (a b : ℕ) : ((a * b : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) := by
  push_cast; ring

/-- The integer cast of a sum is the sum of the casts. -/
theorem natCast_add_eq (a b : ℕ) : ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) := by
  push_cast; ring

/-- Casting a *guarded* subtraction: when `b ≤ a`, `((a - b : ℕ) : ℤ) = a - b`. -/
theorem natCast_sub_eq (a b : ℕ) (h : b ≤ a) : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by
  push_cast [h]; ring

/-- Two naturals are equal exactly when their integer casts are. -/
theorem natCast_inj_iff (a b : ℕ) : (a : ℤ) = (b : ℤ) ↔ a = b := Nat.cast_inj

/-- The cast of a natural is nonnegative. -/
theorem natCast_nonneg' (a : ℕ) : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a

/-- A bound on the absolute value bounds the square: `|x| ≤ s` gives `x^2 ≤ s^2`. -/
theorem sq_le_sq_of_abs_le (x s : ℤ) (h : |x| ≤ s) : x ^ 2 ≤ s ^ 2 := by
  have h0 : 0 ≤ s := le_trans (abs_nonneg x) h
  calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ s ^ 2 := by nlinarith [abs_nonneg x]

/-- Cancelling a positive factor in a strict inequality. -/
theorem lt_of_mul_lt_mul_left' (t a b : ℤ) (ht : 0 < t) (h : t * a < t * b) : a < b :=
  lt_of_mul_lt_mul_left h ht.le

/-- Cancelling a positive factor in a weak inequality. -/
theorem le_of_mul_le_mul_left' (t a b : ℤ) (ht : 0 < t) (h : t * a ≤ t * b) : a ≤ b :=
  le_of_mul_le_mul_left h ht

/-- A product of integers is positive when both factors are. -/
theorem mul_pos' (a b : ℤ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := mul_pos ha hb

/-- Order-preserving multiplication by a nonnegative integer. -/
theorem mul_le_mul_of_nonneg_left' (a b c : ℤ) (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h ha

/-- The square of an integer is nonnegative. -/
theorem sq_nonneg' (x : ℤ) : 0 ≤ x ^ 2 := sq_nonneg x

/-- A nonzero integer has a positive square. -/
theorem sq_pos_of_ne_zero' (x : ℤ) (h : x ≠ 0) : 0 < x ^ 2 := by positivity

end NTGame
