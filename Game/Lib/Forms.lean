import Mathlib.Data.Int.Basic

/-! # `NTGame.Lib.Forms`: binary quadratic forms `Q` and prime/integer representations `Rep`.

Local definitions owned by the Triples lane (`W7.7 composeNorms`) and designed for direct
promotion to a shared module by the integrator for `W8` (`Lattice`) and `W9` (`Cox`).
-/

namespace NTGame

/-- The binary quadratic form `Q d a b = a^2 + d * b^2` over `ℤ`. -/
def Q (d a b : ℤ) : ℤ := a ^ 2 + d * b ^ 2

/-- A natural number `p` is represented by `x^2 + d * y^2` over `ℤ`. -/
def Rep (d : ℤ) (p : ℕ) : Prop := ∃ a b : ℤ, Q d a b = (p : ℤ)

end NTGame
