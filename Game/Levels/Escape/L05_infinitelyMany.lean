import Game.Levels.Escape.L04_largerPrime

World "Escape"
Level 5
Title "Boss: infinitely many primes"

Introduction "
`{p : ℕ | p.Prime}` is the **set** of primes, and `a ∈ {p : ℕ | p.Prime}` *means* `a.Prime`
(so `exact hp` proves a membership from `hp : a.Prime`). `Set.Infinite S` is defined as
`¬ Set.Finite S`, so the proof starts with `intro hfin`, assuming the set is finite.

A finite set of naturals has an upper bound: the card `finite_bounded S hfin` gives `N` with
`∀ x ∈ S, x ≤ N`. But `largerPrime N` produces a prime `p > N`, which is in the set, so
`p ≤ N`: contradiction, by `omega`.
"

/-- The set of primes is infinite. -/
TheoremDoc NTGame.infinitelyMany as "infinitelyMany" in "Proved here"

namespace NTGame

/-- There are infinitely many primes. -/
Statement infinitelyMany : Set.Infinite {p : ℕ | p.Prime} := by
  Hint "Assume finiteness: `intro hfin`."
  intro hfin
  Hint "Bound the set: `obtain ⟨N, hN⟩ := finite_bounded _ {hfin}` (the underscore lets Lean fill in the set)."
  obtain ⟨N, hN⟩ := finite_bounded {p : ℕ | p.Prime} hfin
  Hint "Find a prime beyond `{N}`: `obtain ⟨p, hNp, hp⟩ := largerPrime {N}`."
  obtain ⟨p, hNp, hp⟩ := largerPrime N
  Hint "`{p}` is in the set because it is prime, so `{hN} {p} {hp} : {p} ≤ {N}` (membership in a
  set-builder set is the property itself). That contradicts `{hNp}`: `omega`."
  Hint (hidden := true) "`have hle := {hN} {p} {hp}` then `omega`."
  have hle := hN p hp
  omega

end NTGame

Conclusion "
**World complete.** You proved `Set.Infinite {p : ℕ | p.Prime}` from your own
`largerPrime`, and the same argument with membership in place of primality is stored as the
reward `infinite_of_unbounded`: any set of naturals with elements beyond every bound is
infinite. Both return in **Primes with a return address**, where the primes are counted
within residue classes.
"

NewTheorem NTGame.finite_bounded
NewDefinition Set.Infinite
