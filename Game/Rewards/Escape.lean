import Game.Levels.Escape
-- Reward modules import the world *aggregator* (not a single level): the game extension merges
-- world records by "last module wins", so a later-loaded module whose state predates the
-- aggregator's `Title`/`Introduction` would blank them in game.json (seen for Escape/Triples).

/-! # Rewards of World 4. -/

namespace NTGame

/-- Any set of naturals with elements beyond every bound is infinite (same argument as
`infinitelyMany`, with membership in place of primality). -/
theorem infinite_of_unbounded (S : Set ℕ) (h : ∀ N : ℕ, ∃ x ∈ S, N < x) : S.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := finite_bounded S hfin
  obtain ⟨x, hxS, hNx⟩ := h N
  have hle := hN x hxS
  omega

/-- The set of primes is unbounded. -/
theorem primes_unbounded (N : ℕ) : ∃ x ∈ {p : ℕ | p.Prime}, N < x := by
  obtain ⟨p, hNp, hp⟩ := largerPrime N
  exact ⟨p, hp, hNp⟩

end NTGame
