import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! # `NTGame.Lib.EuclidTools`: the mechanics behind Euclid's algorithm.

Library cards for World 3. Each is a plain fact about `Nat.gcd`, division with remainder,
or the least witness of a property; none is the conclusion of a level. -/

namespace NTGame

/-- Division with remainder, cast to the integers: `b = (b / a) * a + b % a`. -/
theorem divModCast (a b : ℕ) : (b : ℤ) = ((b / a : ℕ) : ℤ) * (a : ℤ) + ((b % a : ℕ) : ℤ) := by
  have h : ((a * (b / a) + b % a : ℕ) : ℤ) = (b : ℤ) := by rw [Nat.div_add_mod]
  rw [Nat.cast_add, Nat.cast_mul] at h
  rw [← h]
  ring

/-- The natural number `1`, cast to the integers, is `1`. -/
theorem natCast_one_eq : ((1 : ℕ) : ℤ) = 1 := Nat.cast_one

end NTGame
