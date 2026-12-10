import Game.Levels.Euclid
import Game.Lib.ClockTools
import Game.Doc.ClockCards

World "Clock"
Level 1
Title "Two times on the same clock"

Introduction "
Welcome to **The modular clock**. For any natural number `m`, `ZMod m` is the ring of
integers modulo `m` — arithmetic on a clock with `m` hours. Casting an integer `a : ℤ`
onto the clock is written `(a : ZMod m)`.

Two integers land at the same hour on the `m`-clock precisely when `m` divides their
difference. Notice that `m` does **not** need to be prime here: composite clocks like
`ZMod 4` and `ZMod 6` obey the exact same rule.

You have two **Library** cards bridging `ZMod m` and divisibility through integer congruence
`a ≡ b [ZMOD (m : ℤ)]`:

* `zmod_intCast_eq_iff_modEq a b m : (a : ZMod m) = (b : ZMod m) ↔ a ≡ b [ZMOD (m : ℤ)]`
* `int_modEq_iff_dvd a b n : a ≡ b [ZMOD n] ↔ n ∣ b - a`

Watch the sign order in the second card: `b - a`, not `a - b`.

This world also introduces two handy proof moves: `change T` replaces the goal with a
definitionally equal statement `T`, and `simpa only [cards] using h` rewrites both the goal
and a hypothesis `h` using *only* the listed cards. For instance, if `h : 1 * x = y`, then
`simpa only [one_mul] using h` closes `x = y`.

Chain the two library equivalences to prove `sameClock`.
"

/-- Two integer casts agree in `ZMod m` iff `(m : ℤ) ∣ b - a`. -/
TheoremDoc NTGame.sameClock as "sameClock" in "Proved here"

namespace NTGame

/-- Equality of integer casts in `ZMod m` is divisibility of the difference by `m`. -/
Statement sameClock (a b : ℤ) (m : ℕ) :
    (a : ZMod m) = (b : ZMod m) ↔ (m : ℤ) ∣ b - a := by
  Hint "Rewrite the left-hand side `(a : ZMod m) = (b : ZMod m)` into an integer congruence
  using `zmod_intCast_eq_iff_modEq`."
  Hint (hidden := true) "Type `rw [zmod_intCast_eq_iff_modEq]` to turn the goal into
  `{a} ≡ {b} [ZMOD ↑{m}] ↔ ↑{m} ∣ {b} - {a}`."
  Branch
    rw [zmod_intCast_eq_iff_modEq, int_modEq_iff_dvd]
  rw [zmod_intCast_eq_iff_modEq]
  Hint "Now the left side is an integer congruence. Which library card equates it to
  `({m} : ℤ) ∣ {b} - {a}`?"
  Hint (hidden := true) "Close the goal with `exact int_modEq_iff_dvd {a} {b} {m}` (or
  `rw [int_modEq_iff_dvd]`)."
  exact int_modEq_iff_dvd a b m

end NTGame

Conclusion "
You now have the exact dictionary between equality on the `m`-clock and divisibility in `ℤ`:

    (a : ZMod m) = (b : ZMod m) ↔ (m : ℤ) ∣ b - a

Specializing one side to `0` gives the two zero-cast cards also unlocked here:
`zmod_intCast_eq_zero_iff_dvd` (`(a : ZMod m) = 0 ↔ (m : ℤ) ∣ a`) and
`zmod_natCast_eq_zero_iff_dvd` (`(a : ZMod m) = 0 ↔ m ∣ a`). Both work for composite
moduli too, and will drive divisibility-from-modular-roots in Worlds 6 and 8.
"

NewTactic change simpa
NewDefinition ZMod
NewTheorem NTGame.zmod_intCast_eq_iff_modEq NTGame.int_modEq_iff_dvd
  NTGame.zmod_intCast_eq_zero_iff_dvd NTGame.zmod_natCast_eq_zero_iff_dvd
