import Game.Levels.Cox.L02_negTwoRoot

World "Cox"
Level 3
Title "Fold the multiplier 2"

Introduction "
Now open Lock 2 (**descent**) of Door 1. When `smallMultiple` runs with `d = 2`, it produces
`0 < m < 3`, so either `m = 1` (already done) or `m = 2`:

    Q 2 a b = 2 * p   i.e.   a ^ 2 + 2 * b ^ 2 = 2 * p

Work out a concrete example first: `2 * 11 = 22 = 2 ^ 2 + 2 * 3 ^ 2`. Notice that `a = 2` is
even (`a = 2 * 1`), while `b = 3` is **not** halved! Dividing `4 * 1 ^ 2 + 2 * 3 ^ 2 = 2 * 11`
by `2` swaps the roles of the coordinates:

    11 = 3 ^ 2 + 2 * 1 ^ 2

so the new pair is `(b, a / 2)`, **not** `(a / 2, b / 2)`.

In general:
1. Unfold `Q` in `h`; `omega` gives `a ^ 2 % 2 = 0`.
2. Rewrite with `int_sq_emod a 2` and split `int_emod_two_cases a` to deduce `a % 2 = 0`.
3. Put `c := a / 2` (so `a = 2 * c`), supply witnesses `(b, c)`, and cancel the factor `2`
   exactly in `ℤ` via `2 * (b ^ 2 + 2 * c ^ 2) = 2 * p` and `linarith`.
"

/-- **[Descent]** If `Q 2 a b = 2 * p`, then `p` is itself represented by `Q 2` (via `(b, a / 2)`). -/
TheoremDoc NTGame.halveTwoNorm as "halveTwoNorm" in "Proved here"

namespace NTGame

/-- Folding a norm multiple of `2` for `Q 2`: `a ^ 2 + 2 * b ^ 2 = 2 * p` yields `x ^ 2 + 2 * y ^ 2 = p`. -/
Statement halveTwoNorm (p a b : ℤ) (h : Q 2 a b = 2 * p) :
    ∃ x y : ℤ, Q 2 x y = p := by
  Hint "Unfold `Q` in `{h}`, deduce `{a} ^ 2 % 2 = 0` by `omega`, then use `int_sq_emod {a} 2`
  and `int_emod_two_cases {a}` to prove `{a} % 2 = 0`."
  unfold Q at h
  have ha2sq : a ^ 2 % 2 = 0 := by omega
  have ha2 : a % 2 = 0 := by
    rw [int_sq_emod a 2] at ha2sq
    rcases int_emod_two_cases a with h0 | h1
    · exact h0
    · rw [h1] at ha2sq
      norm_num at ha2sq
  Hint "Set `let c := {a} / 2` (so `{a} = 2 * c`), supply the pair `({b}, c)`, and divide
  `2 * ({b} ^ 2 + 2 * c ^ 2) = 2 * {p}` by `2` using `ring` and `linarith`."
  Hint (hidden := true) "
  let c := {a} / 2
  have ha : {a} = 2 * c := by omega
  refine ⟨{b}, c, ?_⟩
  unfold Q
  have h2 : 2 * ({b} ^ 2 + 2 * c ^ 2) = 2 * {p} := by
    rw [← {h}, ha]
    ring
  linarith"
  let c := a / 2
  have ha : a = 2 * c := by omega
  refine ⟨b, c, ?_⟩
  unfold Q
  have h2 : 2 * (b ^ 2 + 2 * c ^ 2) = 2 * p := by
    rw [← h, ha]
    ring
  linarith

end NTGame

Conclusion "
Exact division by `2` in `ℤ`, swapping `(a, b)` to `(b, a / 2)`. In the ring `ℤ[√-2]`, this is
dividing `a + b√-2` by `√-2` (`(2c + b√-2) / √-2 = b - c√-2`), without ever leaving the
integers.

Both locks of Door 1 are now in your hands. Next, assemble the full classification of primes of
the form `x ^ 2 + 2 * y ^ 2`.
"

NewTheorem NTGame.int_emod_two_cases
