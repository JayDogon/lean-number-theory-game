import Game.Levels.Divisors
import Game.Doc.EuclidCards

World "Euclid"
Level 1
Title "The universal property of the gcd"

Introduction "
`Nat.gcd a b` is the greatest common divisor. You will never compute it in this world; you
will use what characterises it: it divides both numbers (`Nat.gcd_dvd_left`,
`Nat.gcd_dvd_right`), and anything dividing both numbers divides it (`Nat.dvd_gcd`). The
three cards are in the inventory, labelled *Library*. Together they say exactly

    d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b

and that is this level. Note that `(0, 0)` is included: `Nat.gcd 0 0 = 0`, and the statement
is still true.

An `↔` is two implications. `constructor` splits it into the two goals `→` and `←`, which
you prove one at a time under bullets `·`. On the way you will need the `chainDivisor` card
from the last world: `d ∣ gcd` and `gcd ∣ a` chain to `d ∣ a`.

From now on, `a.Coprime b` means `Nat.gcd a b = 1` (see the `Nat.Coprime` card); it will
appear from level 4 on.
"

/-- `d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b`. -/
TheoremDoc NTGame.gcdTest as "gcdTest" in "Proved here"

namespace NTGame

/-- A number divides the gcd exactly when it divides both numbers. -/
Statement gcdTest (d a b : ℕ) : d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b := by
  Hint "Split the equivalence with `constructor`."
  constructor
  · Hint "Assume the left side: `intro h`."
    intro h
    Hint "Both halves of the goal come from `{h} : {d} ∣ Nat.gcd {a} {b}` by chaining with
    `Nat.gcd_dvd_left {a} {b}` and `Nat.gcd_dvd_right {a} {b}`. Split the `∧` with
    `constructor` first."
    constructor
    · Hint (hidden := true) "`exact chainDivisor {d} (Nat.gcd {a} {b}) {a} {h} (Nat.gcd_dvd_left {a} {b})`"
      exact chainDivisor d (Nat.gcd a b) a h (Nat.gcd_dvd_left a b)
    · Hint (hidden := true) "`exact chainDivisor {d} (Nat.gcd {a} {b}) {b} {h} (Nat.gcd_dvd_right {a} {b})`"
      exact chainDivisor d (Nat.gcd a b) b h (Nat.gcd_dvd_right a b)
  · intro h
    Hint "`{h}` is a pair of divisibilities; take it apart with `obtain ⟨h1, h2⟩ := {h}` (the
    same brackets as for a witness), then use `Nat.dvd_gcd`."
    obtain ⟨h1, h2⟩ := h
    Hint (hidden := true) "`exact Nat.dvd_gcd {h1} {h2}`"
    exact Nat.dvd_gcd h1 h2

end NTGame

Conclusion "
A characterisation, not a computation: `gcdTest` is the card you will use whenever a common
divisor must be compared with the gcd. Next, the arithmetic behind Euclid's algorithm.
"

NewTheorem Nat.gcd_dvd_left Nat.gcd_dvd_right Nat.dvd_gcd
NewDefinition Nat.gcd Nat.Coprime
