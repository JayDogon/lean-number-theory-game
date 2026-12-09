import Game.Levels.Cox.L03_halveTwoNorm

/-! # Earned corollaries for World 9 (`Cox`)

Ordinary proved corollaries derived from completed earlier levels — strictly noncircular
(note that `Game.Levels.Cox.L04_primeFormTwo` is **not** imported here).
-/

namespace NTGame

/-- **[Descent corollary]** Noncircular root-to-form bridge for `d = 2`: if `p` is prime and
`-2` has a square root modulo `p`, then `p = x ^ 2 + 2 * y ^ 2` for integers `x, y`.
Proved directly from `smallMultiple` and `halveTwoNorm` without assuming `primeFormTwo`. -/
theorem twoFromRoot (p : ℕ) (hp : p.Prime) (h : Root 2 p) : Rep 2 p := by
  obtain ⟨a, b, m, hm0, hm3, hQ⟩ := smallMultiple p hp 2 (by omega) h
  by_cases hm1 : m = 1
  · exact ⟨a, b, by rw [hQ, hm1]; ring⟩
  · have hm2 : m = 2 := by omega
    have h2 : Q 2 a b = 2 * (p : ℤ) := by rw [hQ, hm2]; ring
    exact halveTwoNorm (p : ℤ) a b h2

end NTGame
