import Game.Levels.Escape.L03_factorialEscape

World "Escape"
Level 4
Title "A prime beyond any bound"

Introduction "
For every `n` there is a prime `p > n`. Take a prime factor of `n! + 1`: it exists by
`primeFactor` because `1 < n! + 1` (`Nat.factorial_pos n : 0 < n!`, even for `n = 0, 1`),
and it is `> n` by `factorialEscape`.

`primeFactor` returns `p.Prime ∧ p ∣ n! + 1`; the goal wants `n < p ∧ p.Prime`. Reordering a
conjunction changes nothing mathematically: unpack with `obtain ⟨p, hp, hpd⟩` and rebuild with
`exact ⟨p, _, hp⟩`.
"

/-- For every `n` there is a prime `p > n`. -/
TheoremDoc NTGame.largerPrime as "largerPrime" in "Proved here"

namespace NTGame

/-- There is a prime beyond any bound. -/
Statement largerPrime (n : ℕ) : ∃ p : ℕ, n < p ∧ p.Prime := by
  Hint "Record positivity of the factorial: `have hpos := Nat.factorial_pos n`."
  have hpos := Nat.factorial_pos n
  Hint "Get a prime factor of `Nat.factorial n + 1`:
  `obtain ⟨p, hp, hpd⟩ := primeFactor (Nat.factorial n + 1) (by omega)`."
  obtain ⟨p, hp, hpd⟩ := primeFactor (Nat.factorial n + 1) (by omega)
  Hint "Offer `{p}`: its size comes from `factorialEscape n {p} {hp} {hpd}`."
  Hint (hidden := true) "`exact ⟨{p}, factorialEscape n {p} {hp} {hpd}, {hp}⟩`"
  exact ⟨p, factorialEscape n p hp hpd, hp⟩

end NTGame

Conclusion "
`largerPrime` is the unbounded form of *there are infinitely many primes*. The boss states
it as a fact about the **set** of primes.
"

NewTheorem Nat.factorial_pos
