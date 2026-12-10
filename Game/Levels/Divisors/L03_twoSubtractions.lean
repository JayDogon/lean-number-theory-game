import Game.Levels.Divisors.L02_chainDivisor
import Game.Doc.DivisorsCards
import Game.Lib.CastOrder

World "Divisors"
Level 3
Title "Two subtractions"

Introduction "
Natural numbers and integers do **not** subtract the same way.

* On `ℕ`, subtraction **truncates** at zero: whenever `a ≤ b`, `a - b = 0`. In particular,
  `2 - 5 = 0` in `ℕ`.
* On `ℤ`, subtraction is **signed**: `(2 : ℤ) - (5 : ℤ) = -3`, and adding `b` back always
  recovers `a`.

Because `((2 - 5 : ℕ) : ℤ) = 0 ≠ -3 = (2 : ℤ) - (5 : ℤ)`, casting to `ℤ` does **not**
commute with natural subtraction in general — cast operands *before* subtracting, or use
the guarded card `natCast_sub_eq` only when you already know `b ≤ a`.

The goal here is a **conjunction** (`∧`): two statements to prove side by side. Three new
moves handle it cleanly:

* `constructor` splits `P ∧ Q` into two separate subgoals. Focus each one with a bullet `·`
  (type `\\.` or copy `·`; use **Shift+Enter** for a new line inside one bulleted move).
* `omega` decides linear arithmetic and discrete order over `ℕ` and `ℤ` (including
  truncated natural subtraction).
* `ring` proves algebraic identities in any commutative ring, such as signed integer
  cancellation.
"

/-- Contrasts truncated subtraction on `ℕ` with signed subtraction on `ℤ`. -/
TheoremDoc NTGame.twoSubtractions as "twoSubtractions" in "Proved here"

namespace NTGame

/-- On `ℕ`, `a ≤ b` forces `a - b = 0`; on `ℤ`, `((a : ℤ) - (b : ℤ)) + b = a`. -/
Statement twoSubtractions (a b : ℕ) :
    (a ≤ b → a - b = 0) ∧ (((a : ℤ) - (b : ℤ)) + b = a) := by
  Hint "Split the conjunction into its two subgoals with `constructor`."
  Hint (hidden := true) "Type `constructor`, then prove each half under its own bullet `·`."
  Branch
    exact ⟨fun h => by omega, by ring⟩
  constructor
  · Hint "First half: an implication on `ℕ`. Open it with `intro h`, then let `omega` handle
    truncated natural subtraction."
    Hint (hidden := true) "Type `intro h` (or combine on two lines with Shift+Enter) and then
    `omega`."
    intro h
    Hint "Now `{h} : {a} ≤ {b}` is in the context. `omega` decides this discrete-order goal."
    omega
  · Hint "Second half: a signed identity in `ℤ` (`↑{a}` is `{a}` cast to `ℤ`). `ring` closes
    pure ring identities in one move."
    Hint (hidden := true) "Type `ring` (or `omega` — both close this identity, though `ring`
    is the right tool for general polynomial identities)."
    Branch
      omega
    ring

end NTGame


Conclusion "
Two worlds of subtraction, two solvers with different jobs:

* `omega` knows integer and natural **order** (including `a ≤ b → a - b = 0` on `ℕ`).
* `ring` knows **algebraic identities** (like `(x - y) + y = x` or `(x + y)^2 = x^2 + 2*x*y + y^2`),
  even when the expression is nonlinear.

Whenever you want signed differences in later worlds, cast the naturals to `ℤ` *before*
subtracting. If you truly have a natural subtraction `a - b` with a proof `h : b ≤ a`, the
library card `natCast_sub_eq` turns `((a - b : ℕ) : ℤ)` into `(a : ℤ) - (b : ℤ)`.
"

NewTactic constructor omega ring
NewTheorem NTGame.natCast_sub_eq
