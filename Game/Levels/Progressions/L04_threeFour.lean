import Game.Levels.Progressions.L03_newMinusFactor

World "Progressions"
Level 4
Title "Unboundedly many primes 3 mod 4"

Introduction "
We write `UnboundedClass q c` for the statement that there are arbitrarily large primes with
remainder `c` modulo `q`:

    UnboundedClass q c   means   ∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ p % q = c

Prove `UnboundedClass 4 3`: beyond every natural number `n`, there is a prime `p > n` with
`p % 4 = 3`.

Start with `intro n` and consider the number `N := 4 * Nat.factorial n - 1`. Verify that
`N % 4 = 3` (remember `0 < Nat.factorial n` from `Nat.factorial_pos n` so `4 * n! ≥ 4` and
the subtraction never underflows, even at `n = 0`!). Then `minusFactor` selects a prime
divisor `p ∣ N` with `p % 4 = 3`, and `newMinusFactor` guarantees `n < p`.

Why couldn't you just pick *any* prime factor of `N`? Look at `35 = 5 * 7 ≡ 3 (mod 4)`: its
prime factor `5` is `1 mod 4`, not `3 mod 4`! That is exactly why Level 2 (`minusFactor`)
was needed.
"

/-- There are arbitrarily large primes congruent to `3` modulo `4`. -/
TheoremDoc NTGame.threeFour as "threeFour" in "Proved here"

namespace NTGame

/-- The primes congruent to `3` modulo `4` form an unbounded class. -/
Statement threeFour : UnboundedClass 4 3 := by
  Hint "Unfold the universal quantifier with `intro n`, verify `(4 * Nat.factorial n - 1) % 4 = 4 - 1`
  using `Nat.factorial_pos n`, then combine `minusFactor` and `newMinusFactor`."
  Hint (hidden := true) "Write:
  ```lean
  intro n
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hmod : (4 * Nat.factorial n - 1) % 4 = 4 - 1 := by omega
  obtain ⟨p, hp, hpdvd, hpmod⟩ := minusFactor 4 (4 * Nat.factorial n - 1) (by left; rfl) hmod
  have hlt : n < p := newMinusFactor 4 n p (by left; rfl) hp hpdvd
  exact ⟨p, hlt, hp, hpmod⟩
  ```"
  intro n
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hmod : (4 * Nat.factorial n - 1) % 4 = 4 - 1 := by omega
  obtain ⟨p, hp, hpdvd, hpmod⟩ := minusFactor 4 (4 * Nat.factorial n - 1) (by left; rfl) hmod
  have hlt : n < p := newMinusFactor 4 n p (by left; rfl) hp hpdvd
  exact ⟨p, hlt, hp, hpmod⟩

end NTGame

Conclusion "
You proved `UnboundedClass 4 3`: for every `n`, `4 * n! - 1` produces a prime `p > n` with
`p % 4 = 3`. By World 4's `infinite_of_unbounded` corollary, `{p : ℕ | p.Prime ∧ p % 4 = 3}`
is infinite!

Next, transfer the exact same mechanism to modulus `6`.
"

NewDefinition NTGame.UnboundedClass
