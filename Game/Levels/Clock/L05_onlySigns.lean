import Game.Levels.Clock.L04_orderDivides

World "Clock"
Level 5
Title "Only two square roots of one"

Introduction "
On a composite clock, `1` can have *more* than two square roots: modulo `8`, all four odd
residues `1, 3, 5, 7` satisfy `z ^ 2 = 1`.

On a **prime** clock `ZMod p` (`[Fact p.Prime]`), that cannot happen: `ZMod p` is a field,
so a product vanishes only when one of its factors vanishes (`mul_eq_zero`). Factor
`z ^ 2 - 1` as `(z - 1) * (z + 1)` and read off the two roots `z = 1` or `z = -1`. Notice
that when `p = 2`, the statement still holds — the two answers `1` and `-1` simply coincide.

Three **Library** cards are unlocked for this step:

* `mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`
* `sub_eq_zero : a - b = 0 ↔ a = b`
* `eq_neg_of_add_eq_zero_left : a + b = 0 → a = -b`

For example, from `hx : (x - 3) * (x + 5) = 0`, `rcases mul_eq_zero.mp hx with h1 | h2`
splits into `x - 3 = 0` (closed by `sub_eq_zero.mp`) and `x + 5 = 0` (closed by
`eq_neg_of_add_eq_zero_left`).
"

/-- In `ZMod p` for prime `p`, the only solutions to `z ^ 2 = 1` are `1` and `-1`. -/
TheoremDoc NTGame.onlySigns as "onlySigns" in "Proved here"

namespace NTGame

/-- On a prime clock, `z ^ 2 = 1` implies `z = 1 ∨ z = -1`. -/
Statement onlySigns (p : ℕ) [Fact p.Prime] (z : ZMod p) (h : z ^ 2 = 1) :
    z = 1 ∨ z = -1 := by
  Hint "First show `have hfac : ({z} - 1) * ({z} + 1) = 0` using `calc`, `ring`, and `rw [{h}]`."
  Hint (hidden := true) "Write:
  ```lean
  have hfac : ({z} - 1) * ({z} + 1) = 0 := by
    calc ({z} - 1) * ({z} + 1) = {z} ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [{h}]
      _ = 0 := by ring
  ```"
  have hfac : (z - 1) * (z + 1) = 0 := by
    calc (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := by ring
  Hint "Now split `mul_eq_zero.mp hfac` into two branches with `rcases`."
  Hint (hidden := true) "Type `rcases mul_eq_zero.mp hfac with h1 | h2`."
  rcases mul_eq_zero.mp hfac with h1 | h2
  · Hint "In this branch `{z} - 1 = 0`. Choose `left` and apply `sub_eq_zero.mp`."
    Hint (hidden := true) "Type `left` then `exact sub_eq_zero.mp h1`."
    left
    exact sub_eq_zero.mp h1
  · Hint "In this branch `{z} + 1 = 0`. Choose `right` and apply `eq_neg_of_add_eq_zero_left`."
    Hint (hidden := true) "Type `right` then `exact eq_neg_of_add_eq_zero_left h2`."
    right
    exact eq_neg_of_add_eq_zero_left h2

end NTGame

Conclusion "
In any field `ZMod p`, `z ^ 2 = 1` forces `z = 1` or `z = -1`.

In the boss level (Level 8), you will take a unit `u` of order `4` and apply `onlySigns` to
`z = (u ^ 2 : ZMod p)`: its square is `1`, it cannot be `1` (otherwise `4 ∣ 2`), so it must
be `-1` — giving a square root of `-1`!
"

NewTheorem mul_eq_zero sub_eq_zero eq_neg_of_add_eq_zero_left
