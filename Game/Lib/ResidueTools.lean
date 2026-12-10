import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # `NTGame.Lib.ResidueTools`: residue arithmetic and small-modulus case tables.

Support module, proof-checked, imported by World 7 (`Triples`) and reusable by later worlds.
Provides elementary remainder transport (`%` over `+`, `*`, `^`, and `ℕ → ℤ` casts) and finite
case enumerations on small moduli; none of these is a level's conclusion.
-/

namespace NTGame

/-- Every integer has remainder `0`, `1`, `2`, or `3` modulo `4`. -/
theorem int_emod_four_cases (x : ℤ) :
    x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
  omega

/-- Squaring commutes with taking remainder modulo `m` on `ℤ`. -/
theorem int_sq_emod (x m : ℤ) : x ^ 2 % m = (x % m) ^ 2 % m := by
  rw [sq, sq, Int.mul_emod]

/-- Addition commutes with taking remainder modulo `m` on `ℤ`. -/
theorem int_add_emod (x y m : ℤ) : (x + y) % m = (x % m + y % m) % m :=
  Int.add_emod x y m

/-- Translating a natural remainder modulo `4` to an integer remainder modulo `4`. -/
theorem natCast_sq_emod_four (n : ℕ) : ((n ^ 2 % 4 : ℕ) : ℤ) = (n : ℤ) ^ 2 % 4 := by
  push_cast
  rfl

/-- Every natural number is even (`% 2 = 0`) or odd (`% 2 = 1`). -/
theorem nat_mod_two_cases (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by
  omega

/-- Addition commutes with taking remainder modulo `m` on `ℕ`. -/
theorem nat_add_mod (a b m : ℕ) : (a + b) % m = (a % m + b % m) % m :=
  Nat.add_mod a b m

/-- Squaring preserves parity on `ℕ`: `n ^ 2 % 2 = n % 2`. -/
theorem nat_sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rw [sq, Nat.mul_mod]
  rcases nat_mod_two_cases n with h | h <;> rw [h]

/-- An odd natural number has square congruent to `1` modulo `4`. -/
theorem odd_sq_mod_four (n : ℕ) (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  let q := n / 2
  have hk : n = 2 * q + 1 := by omega
  have hsq : n ^ 2 = 4 * (q * q + q) + 1 := by
    rw [hk]; ring
  rw [hsq]
  omega

/-- A natural number with remainder `0` mod `2` is divisible by `2`. -/
theorem dvd_two_of_mod_two_eq_zero (n : ℕ) (h : n % 2 = 0) : 2 ∣ n :=
  ⟨n / 2, by omega⟩

/-- A natural number divisible by `2` has remainder `0` mod `2`. -/
theorem mod_two_eq_zero_of_dvd_two (n : ℕ) (h : 2 ∣ n) : n % 2 = 0 := by
  obtain ⟨k, hk⟩ := h
  omega

end NTGame
