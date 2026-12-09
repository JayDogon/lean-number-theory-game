import Game.Levels.Progressions
import Game.Rewards.Escape

/-! # Rewards of World 6: infinite-set corollaries for all three prime classes.

Ordinary proved theorems built strictly from earned W6 statements (`threeFour`, `fiveSix`,
`oneFour`) and W4's `NTGame.infinite_of_unbounded` from `Game.Rewards.Escape`.
No Mathlib Dirichlet/AP theorem is imported.
-/

namespace NTGame

/-- Every unbounded prime residue class is an infinite set of natural numbers. -/
theorem unboundedClass_infinite (q c : ℕ) (h : UnboundedClass q c) :
    Set.Infinite {p : ℕ | p.Prime ∧ p % q = c} :=
  infinite_of_unbounded {p : ℕ | p.Prime ∧ p % q = c} fun N => by
    obtain ⟨p, hlt, hp, hmod⟩ := h N
    exact ⟨p, ⟨hp, hmod⟩, hlt⟩

/-- There are infinitely many primes congruent to `3` modulo `4`. -/
theorem infinitelyMany_threeFour : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3} :=
  unboundedClass_infinite 4 3 threeFour

/-- There are infinitely many primes congruent to `5` modulo `6`. -/
theorem infinitelyMany_fiveSix : Set.Infinite {p : ℕ | p.Prime ∧ p % 6 = 5} :=
  unboundedClass_infinite 6 5 fiveSix

/-- There are infinitely many primes congruent to `1` modulo `4`. -/
theorem infinitelyMany_oneFour : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 1} :=
  unboundedClass_infinite 4 1 oneFour

end NTGame
