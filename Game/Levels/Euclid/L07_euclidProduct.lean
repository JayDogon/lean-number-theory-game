import Game.Levels.Euclid.L06_primeFactor

World "Euclid"
Level 7
Title "Boss: Euclid's lemma"

Introduction "
**A prime dividing a product divides one of the factors.** This is what makes primes prime,
and it is false for composite numbers: `6 ∣ 2 * 3` but `6 ∤ 2` and `6 ∤ 3`.

Everything is in place. Split on whether `p ∣ a` (`by_cases hpa : p ∣ a`). If yes, `left`.
If not, `primeOrCoprime` makes `p` coprime to `a`, and `cancelCoprime` cancels `a` out of
`p ∣ a * b`.
"

/-- Euclid's lemma: a prime dividing `a * b` divides `a` or `b`. -/
TheoremDoc NTGame.euclidProduct as "euclidProduct" in "Proved here"

namespace NTGame

/-- Euclid's lemma. -/
Statement euclidProduct (p a b : ℕ) (hp : p.Prime) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  Hint "Split on `{p} ∣ {a}`: `by_cases hpa : {p} ∣ {a}`."
  by_cases hpa : p ∣ a
  · Hint "`left`, then `exact {hpa}`."
    left
    exact hpa
  · Hint "`right`; then `primeOrCoprime {p} {a} {hp} {hpa}` is `{p}.Coprime {a}` and
    `cancelCoprime {p} {a} {b}` cancels `{a}` from `{h}`."
    Hint (hidden := true) "`exact cancelCoprime {p} {a} {b} (primeOrCoprime {p} {a} {hp} {hpa}) {h}`"
    right
    exact cancelCoprime p a b (primeOrCoprime p a hp hpa) h

end NTGame

Conclusion "
**World complete.** Euclid's lemma is yours as `euclidProduct`, and with it the corollary
for squares: if `p ∣ a * a` then `p ∣ a` (`euclidSquare`), and the same for `a ^ 2`
(`euclidSq`). These three cards drive the escape world, the right-triangle workshop and
the lattice world.

What was never imported: `Nat.Prime.dvd_mul`, `Nat.Coprime.dvd_of_dvd_mul_left`,
`Nat.gcd_eq_gcd_ab`, `Nat.minFac_prime`. You built the engine.
"
