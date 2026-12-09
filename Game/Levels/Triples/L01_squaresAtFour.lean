import Game.Levels.Euclid
import Game.Doc.TriplesCards

World "Triples"
Level 1
Title "Squares modulo four"

Introduction "
Before classifying right triangles, we need one elementary obstruction modulo `4`:

    (x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧ (x ^ 2 + y ^ 2) % 4 ≠ 3

for **every** pair of integers `x, y : ℤ`, including negative ones. Notice that `4` is not
prime — residue tables for composite rings never need primality or division.

Reduce each operand modulo `4` *before* enumerating cases:

1. `int_sq_emod x 4` rewrites `x ^ 2 % 4` to `(x % 4) ^ 2 % 4`.
2. `int_emod_four_cases x` splits `x % 4` into the four cases `0, 1, 2, 3`.
3. In each case, rewrite with the case hypothesis and close the closed numerical literal with
   `norm_num` (e.g. `(3 : ℤ) ^ 2 % 4 = 1`).

That proves the one-square table for any integer. Reuse the **same** table on `y`, rewrite
`(x ^ 2 + y ^ 2) % 4` with `int_add_emod`, and combine the four pairs `(0, 0), (0, 1),
(1, 0), (1, 1)` with `omega` to rule out `3`.

We also unlock `natCast_sq_emod_four`, which translates a natural square mod `4` into an
integer square mod `4` for the next level.
"

/-- Every integer square is `0` or `1` mod `4`, and no sum of two integer squares is `3` mod `4`. -/
TheoremDoc NTGame.squaresAtFour as "squaresAtFour" in "Proved here"

namespace NTGame

/-- Squares modulo `4` are `0` or `1`, so no sum of two squares is `3` modulo `4`. -/
Statement squaresAtFour (x y : ℤ) :
    (x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧ (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  Hint "Start by proving the one-square table as a reusable `have` for any integer `t : ℤ`, or
  prove `hx : {x} ^ 2 % 4 = 0 ∨ {x} ^ 2 % 4 = 1` first."
  have hsq : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    Hint "Introduce `t`, reduce `t ^ 2 % 4` with `rw [int_sq_emod t 4]`, and split `t % 4` with
    `rcases int_emod_four_cases t with h | h | h | h`."
    intro t
    rw [int_sq_emod t 4]
    rcases int_emod_four_cases t with h | h | h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  Hint "Now split the conjunction with `constructor`. The first half is `hsq {x}`."
  constructor
  · exact hsq x
  · Hint "For `({x} ^ 2 + {y} ^ 2) % 4 ≠ 3`, rewrite with `int_add_emod`, then split `hsq {x}`
    and `hsq {y}`, rewrite with each pair, and close each literal with `norm_num` (or `omega`)."
    Hint (hidden := true) "
    rw [int_add_emod]
    rcases hsq {x} with hx | hx
    · rcases hsq {y} with hy | hy
      · rw [hx, hy]; norm_num
      · rw [hx, hy]; norm_num
    · rcases hsq {y} with hy | hy
      · rw [hx, hy]; norm_num
      · rw [hx, hy]; norm_num"
    rw [int_add_emod]
    rcases hsq x with hx | hx
    · rcases hsq y with hy | hy
      · rw [hx, hy]; norm_num
      · rw [hx, hy]; norm_num
    · rcases hsq y with hy | hy
      · rw [hx, hy]; norm_num
      · rw [hx, hy]; norm_num

end NTGame

Conclusion "
Four residues, two possible squares (`0` and `1`), and no way to add two of them to `3`
modulo `4`. That single table applies to negative integers too, and will return twice: in the
next level to force opposite parity on primitive Pythagorean legs, and in World 8 to prove the
necessity direction of Fermat's two-squares theorem.
"

NewTactic norm_num
NewTheorem NTGame.int_emod_four_cases NTGame.int_sq_emod NTGame.int_add_emod
  NTGame.natCast_sq_emod_four
