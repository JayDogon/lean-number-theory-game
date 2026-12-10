import Game.Levels.Triples.L06_makeTriangle

World "Triples"
Level 7
Title "Composition of norms"

Introduction "
A Pythagorean triple expresses a square as a sum of two squares: `a ^ 2 + 1 * b ^ 2`. More
generally, for any integer `d : ℤ`, define the **binary quadratic form**

    Q d a b  :=  a ^ 2 + d * b ^ 2

and say `p : ℕ` is represented by `Q d` (`Rep d p`) when `∃ a b : ℤ, Q d a b = (p : ℤ)`.

This identity — Brahmagupta–Fibonacci for `d = 1`, and its generalisation to **any** signed
integer `d` — shows that products of values of `Q d` remain values of `Q d`:

    Q d a b * Q d c e = Q d (a * c - d * b * e) (a * e + b * c)

Open the definition of `Q` with `unfold Q` and let `ring` verify the polynomial identity. A
short proof is the right proof here: the identity is pure commutative algebra, valid for any
integer `d` (positive, zero, or negative). Positivity of `d` will only matter later, when we
bound sizes in World 8.

Watch what this says — and does *not* say: it **composes** representations
(`Rep d M → Rep d N → Rep d (M * N)`, recorded as an immediate corollary `rep_mul`), not the
converse that factors a represented number back into represented factors.
"

/-- Brahmagupta–Fibonacci norm composition for `Q d a b = a ^ 2 + d * b ^ 2` and any `d : ℤ`. -/
TheoremDoc NTGame.composeNorms as "composeNorms" in "Proved here"

namespace NTGame

/-- The binary quadratic form `Q d` is multiplicative: products of norms are norms. -/
Statement composeNorms (d a b c e : ℤ) :
    Q d a b * Q d c e = Q d (a * c - d * b * e) (a * e + b * c) := by
  Hint "Open the definition of `Q` with `unfold Q` (or `rw [Q, Q, Q]`), then finish with `ring`."
  Hint (hidden := true) "
  unfold Q
  ring"
  Branch
    rw [Q, Q, Q]
    ring
  unfold Q
  ring

end NTGame

Conclusion "
`composeNorms` works for every signed integer `d` — for instance with `d = 1`,
`(a^2 + b^2)(c^2 + e^2) = (ac - be)^2 + (ae + bc)^2`, and with `d = 2` or `d = 3` it composes
norms of `ℤ[√-2]` and `ℤ[√-3]`. Pairing the two displayed coordinates immediately gives the
representation corollary `rep_mul : Rep d M → Rep d N → Rep d (M * N)`.

Now return to right triangles for the World 7 boss: the complete classification of positive
primitive Pythagorean triples up to swapping legs.
"

NewTactic unfold
NewDefinition NTGame.Q NTGame.Rep
