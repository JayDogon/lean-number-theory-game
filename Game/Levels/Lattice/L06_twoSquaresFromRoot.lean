import Game.Levels.Lattice.L05_smallMultiple

World "Lattice"
Level 6
Title "Two squares from a single root"

Introduction "
Specialize `smallMultiple` from Level 5 to `d = 1`.

When `d = 1`, the strict inequality `0 < m ∧ m < 1 + 1` leaves **only** `m = 1`! So
`Q 1 a b = (p : ℤ) * 1 = (p : ℤ)`, which immediately proves `Rep 1 p` (recall
`Rep 1 p` means `∃ a b : ℤ, Q 1 a b = (p : ℤ)`).

Compare this with Fermat's classical infinite descent: descent starts from a multiple
`a ^ 2 + b ^ 2 = m * p` and shrinks `m` step by step. Thue's box argument is so sharp at
`d = 1` that the multiplier is trapped at `m = 1` on the very first shot!

For our running example `p = 13` with root `r = 5` (`5^2 = 25 ≡ -1 (mod 13)`), the box
`Box 3` produced the collision `(0, 0)` and `(2, 3)` (`0 - 5·0 ≡ 2 - 5·3 (mod 13)`), giving
the vector `(-2, -3)` whose norm is `Q 1 (-2) (-3) = 4 + 9 = 13` — multiplier `m = 1` on
the nose.
"

/-- If `p` is prime and `-1` is a square modulo `p`, then `p` is a sum of two integer squares. -/
TheoremDoc NTGame.twoSquaresFromRoot as "twoSquaresFromRoot" in "Proved here"

namespace NTGame

/-- Every prime with a modular square root of `-1` is represented by `x^2 + y^2`. -/
Statement twoSquaresFromRoot (p : ℕ) (hp : p.Prime) (h : Root 1 p) : Rep 1 p := by
  Hint "Call `smallMultiple {p} {hp} 1 (by omega) {h}` and unpack `⟨a, b, m, hm0, hm2, hq⟩`."
  Hint (hidden := true) "
  obtain ⟨a, b, m, hm0, hm2, hq⟩ := smallMultiple {p} {hp} 1 (by omega) {h}
  have hm1 : m = 1 := by omega
  refine ⟨a, b, ?_⟩
  rw [hq, hm1]
  ring"
  obtain ⟨a, b, m, hm0, hm2, hq⟩ := smallMultiple p hp 1 (by omega) h
  Hint "You have `{hm0} : 0 < {m}` and `{hm2} : {m} < 1 + 1`, so `{m} = 1` by `omega`. Keep
  `{a}` and `{b}` as the witnesses for `Rep 1 {p}`."
  have hm1 : m = 1 := by omega
  refine ⟨a, b, ?_⟩
  rw [hq, hm1]
  ring

end NTGame


Conclusion "
No descent needed at `d = 1`: `0 < m < 2` kills every unwanted multiple in one move.

In World 9, when `d = 2` (`m ∈ {1, 2}`) and `d = 3` (`m ∈ {1, 2, 3}`), the extra multipliers
`2` and `3` really can occur — and there you will fold them down by hand. Before that,
finish World 8 by assembling Fermat's full two-squares theorem for primes.
"
