import Game.Levels.Cox.L06_removeThreeNorm

World "Cox"
Level 7
Title "From a root of −3 to x² + 3y²"

Introduction "
Now connect `smallMultiple` (World 8) to `removeThreeNorm` (Level 6) for every **odd** prime
`p` (`hp2 : p ≠ 2`):

    Root 3 p → Rep 3 p

Why is `hp2 : p ≠ 2` required? Because `-3 ≡ 1 ≡ 1 ^ 2 mod 2`, so `Root 3 2` is **true**, yet
`2` is **not** of the form `x ^ 2 + 3 * y ^ 2` (if `y ≠ 0` then `x ^ 2 + 3 * y ^ 2 ≥ 3`, and
`2` is not a square). For `p = 2`, `smallMultiple` hands back the valid multiple `4 = 1^2 + 3·1^2`
(`m = 2`), which `removeThreeNorm` cannot clear because `2` is even!

For any odd prime `p`, `smallMultiple p hp 3` yields `0 < m < 4`, so either `m = 1` (keep
`(a, b)`) or `m = 2 ∨ m = 3` (apply `removeThreeNorm` with `prime_odd_of_ne_two`).
"

/-- **[Descent]** For every odd prime `p`, `Root 3 p → Rep 3 p`. (False at `p = 2`!) -/
TheoremDoc NTGame.threeFromRoot as "threeFromRoot" in "Proved here"

namespace NTGame

/-- For every odd prime `p`, a square root of `-3` modulo `p` produces a representation
`p = x ^ 2 + 3 * y ^ 2`. -/
Statement threeFromRoot (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : Root 3 p) :
    Rep 3 p := by
  Hint "Call `smallMultiple {p} {hp} 3 (by omega) {h}` to obtain `a, b, m` with `0 < m < 4`
  and `Q 3 a b = ({p} : ℤ) * m`."
  obtain ⟨a, b, m, hm0, hm4, hQ⟩ := smallMultiple p hp 3 (by omega) h
  Hint "Branch with `by_cases hm1 : {m} = 1`: when `{m} = 1`, `({a}, {b})` already represents
  `{p}`; otherwise `{m} = 2 ∨ {m} = 3`, and `removeThreeNorm` finishes using
  `prime_odd_of_ne_two {p} {hp} {hp2}`."
  Hint (hidden := true) "
  by_cases hm1 : {m} = 1
  · exact ⟨{a}, {b}, by rw [{hQ}, hm1]; ring⟩
  · have hm23 : {m} = 2 ∨ {m} = 3 := by omega
    have hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} {hp} {hp2}
    have hodd_z : ({p} : ℤ) % 2 = 1 := by omega
    exact removeThreeNorm ({p} : ℤ) {a} {b} {m} hodd_z hm23 {hQ}"
  by_cases hm1 : m = 1
  · exact ⟨a, b, by rw [hQ, hm1]; ring⟩
  · have hm23 : m = 2 ∨ m = 3 := by omega
    have hodd : p % 2 = 1 := prime_odd_of_ne_two p hp hp2
    have hodd_z : (p : ℤ) % 2 = 1 := by omega
    exact removeThreeNorm (p : ℤ) a b m hodd_z hm23 hQ

end NTGame

Conclusion "
Every odd prime admitting a square root of `-3` is represented by `x ^ 2 + 3 * y ^ 2`.

One level remains — the final boss of **The prime atlas**: classifying all primes of the form
`x ^ 2 + 3 * y ^ 2`.
"
