import Game.Levels.Euclid.L01_gcdTest

World "Euclid"
Level 2
Title "One step of the coefficient update"

Introduction "
Euclid's algorithm replaces the pair `(a, b)` by `(r, a)` where `b = q * a + r`. Suppose
the smaller pair already has a combination `g = u * r + v * a`. Then the original pair has
one too: substitute `r = b - q * a` and regroup,

    g = u * (b - q * a) + v * a = (v - u * q) * a + u * b.

This is a ring identity in the integers, so after the substitutions `ring` closes it. The
substitutions are rewrites: `rw [e]` replaces `g` by `u * r + v * a` in the goal, and
`rw [h]` replaces `b` by `q * a + r`. Do not reach for `omega` here: it does not know
products of variables, while `ring` does not know inequalities.
"

/-- The coefficient update of the extended Euclidean algorithm: from `b = q * a + r` and
`g = u * r + v * a` conclude `g = (v - u * q) * a + u * b`. -/
TheoremDoc NTGame.liftBezoutStep as "liftBezoutStep" in "Proved here"

namespace NTGame

/-- If `b = q * a + r` and `g = u * r + v * a` then `g = (v - u * q) * a + u * b`. -/
Statement liftBezoutStep (q r a b g u v : ℤ) (h : b = q * a + r) (e : g = u * r + v * a) :
    g = (v - u * q) * a + u * b := by
  Hint "Substitute: `rw [{e}, {h}]`, then the goal is a polynomial identity."
  Branch
    calc g = u * r + v * a := e
      _ = u * (q * a + r) - u * (q * a) + v * a := by ring
      _ = (v - u * q) * a + u * b := by rw [h]; ring
  rw [e, h]
  Hint (hidden := true) "`ring`"
  ring

end NTGame

Conclusion "
`rw` did the bookkeeping and `ring` the algebra. This card, `liftBezoutStep`, is the
recursion step of the next level: it lifts a combination for `(r, a)` to one for `(a, b)`.
"
