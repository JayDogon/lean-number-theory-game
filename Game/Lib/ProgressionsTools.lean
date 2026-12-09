import Mathlib.Data.Nat.Prime.Defs

/-! # `NTGame.Lib.ProgressionsTools`: `UnboundedClass` and tiny generic residue case-splits.

Support module for W6 (`Progressions`). Defines `UnboundedClass q c` per `design-2026-12-07.md`
and provides two completely generic bounded-remainder enumerations (`mod_four_cases` and
`mod_six_cases`). Neither encodes any multiplicative conclusion or AP theorem.

Integration note: Fable may keep this module standalone or merge `mod_four_cases` /
`mod_six_cases` into `Game/Lib/ResidueTools.lean` if desired; W6 has zero dependency on W7.
-/

namespace NTGame

/-- `UnboundedClass q c` asserts that there are arbitrarily large primes `p` with `p % q = c`. -/
def UnboundedClass (q c : ℕ) : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ p % q = c

/-- Every natural number leaves remainder `0`, `1`, `2`, or `3` modulo `4`. -/
theorem mod_four_cases (x : ℕ) :
    x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
  omega

/-- Every natural number leaves remainder `0`, `1`, `2`, `3`, `4`, or `5` modulo `6`. -/
theorem mod_six_cases (x : ℕ) :
    x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
  omega

end NTGame
