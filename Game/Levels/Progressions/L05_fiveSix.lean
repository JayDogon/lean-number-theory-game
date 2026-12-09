import Game.Levels.Progressions.L04_threeFour

World "Progressions"
Level 5
Title "Unboundedly many primes 5 mod 6"

Introduction "
Transfer the mechanism from Level 4 to modulus `6`: prove `UnboundedClass 6 5`, i.e., beyond
every `n` there is a prime `p > n` with `p % 6 = 5`.

Both `minusFactor` and `newMinusFactor` were proved for `q = 4 ∨ q = 6` specifically — not
as a bogus claim about arbitrary moduli (which would fail at `q = 8`!). Use `6 * n! - 1`
with the `right` branch `q = 6`.
"

/-- There are arbitrarily large primes congruent to `5` modulo `6`. -/
TheoremDoc NTGame.fiveSix as "fiveSix" in "Proved here"

namespace NTGame

/-- The primes congruent to `5` modulo `6` form an unbounded class. -/
Statement fiveSix : UnboundedClass 6 5 := by
  Hint "Follow the Level 4 pattern with `q = 6` and `6 * Nat.factorial n - 1`, supplying
  `by right; rfl` for the `q = 4 ∨ q = 6` hypothesis."
  Hint (hidden := true) "Write:
  ```lean
  intro n
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hmod : (6 * Nat.factorial n - 1) % 6 = 6 - 1 := by omega
  obtain ⟨p, hp, hpdvd, hpmod⟩ := minusFactor 6 (6 * Nat.factorial n - 1) (by right; rfl) hmod
  have hlt : n < p := newMinusFactor 6 n p (by right; rfl) hp hpdvd
  exact ⟨p, hlt, hp, hpmod⟩
  ```"
  intro n
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hmod : (6 * Nat.factorial n - 1) % 6 = 6 - 1 := by omega
  obtain ⟨p, hp, hpdvd, hpmod⟩ := minusFactor 6 (6 * Nat.factorial n - 1) (by right; rfl) hmod
  have hlt : n < p := newMinusFactor 6 n p (by right; rfl) hp hpdvd
  exact ⟨p, hlt, hp, hpmod⟩

end NTGame

Conclusion "
You now have unboundedness — and via World 4's `infinite_of_unbounded`, the infinite-set
corollaries — for both `3 mod 4` and `5 mod 6`:

    Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3}
    Set.Infinite {p : ℕ | p.Prime ∧ p % 6 = 5}

Both relied on the elementary minus-one extraction. Why can't that same trick prove
`UnboundedClass 4 1`? Because a product of `3 mod 4` primes can be `1 mod 4` (`3 * 7 = 21 ≡ 1`),
so `4 * n! + 1` need not have any `1 mod 4` factor at all! The boss level uses a completely
different mechanism: the modular clock from World 5.
"
