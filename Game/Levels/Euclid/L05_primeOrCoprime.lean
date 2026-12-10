import Game.Levels.Euclid.L04_cancelCoprime

World "Euclid"
Level 5
Title "A prime is coprime or divides"

Introduction "
`Nat.Prime p` means: `2 ≤ p`, and every divisor of `p` is `1` or `p`. The card for that
second half is

    Nat.Prime.eq_one_or_self_of_dvd hp m (hm : m ∣ p) : m = 1 ∨ m = p

Apply it to `m = Nat.gcd p a`, which divides `p` by `Nat.gcd_dvd_left p a`. The goal
`p.Coprime a` *is* `Nat.gcd p a = 1`, so the first case is the goal itself. In the second case
`Nat.gcd p a = p`, and since the gcd divides `a` (`Nat.gcd_dvd_right p a`) we would get
`p ∣ a`, contradicting `ha`.

Two new moves for contradictions: `exfalso` replaces any goal by `False`; then `apply ha`
turns `False` into the goal `p ∣ a`, because `ha : ¬ p ∣ a` is the implication `p ∣ a → False`.
Alternatively `by_contra hc` assumes the *negation* of the goal as `hc` and asks for `False`
directly. Primes are at least `2` (`Nat.Prime.two_le hp`), which you will need soon.
"

/-- A prime that does not divide `a` is coprime to `a`. -/
TheoremDoc NTGame.primeOrCoprime as "primeOrCoprime" in "Proved here"

namespace NTGame

/-- A prime not dividing `a` is coprime to `a`. -/
Statement primeOrCoprime (p a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) : p.Coprime a := by
  Hint "What can `Nat.gcd {p} {a}`, a divisor of the prime `{p}`, be? Ask the card:
  `have hg := Nat.Prime.eq_one_or_self_of_dvd {hp} (Nat.gcd {p} {a}) (Nat.gcd_dvd_left {p} {a})`."
  have hg := Nat.Prime.eq_one_or_self_of_dvd hp (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  Hint "Split the disjunction `{hg}` with `rcases {hg} with h1 | hpg`."
  rcases hg with h1 | hpg
  · Hint "`{h1} : Nat.gcd {p} {a} = 1` is the goal `{p}.Coprime {a}` by definition: `exact {h1}`."
    exact h1
  · Hint "`{hpg} : Nat.gcd {p} {a} = {p}` would make `{p} ∣ {a}`, impossible by `{ha}`:
    `exfalso`, `apply {ha}`, then `rw [← {hpg}]` and `exact Nat.gcd_dvd_right {p} {a}`."
    Branch
      by_contra hc
      apply ha
      rw [← hpg]
      exact Nat.gcd_dvd_right p a
    exfalso
    apply ha
    Hint "The goal is `{p} ∣ {a}`. Rewrite `{p}` as the gcd with `rw [← {hpg}]`, then
    `exact Nat.gcd_dvd_right {p} {a}`."
    rw [← hpg]
    exact Nat.gcd_dvd_right p a

end NTGame

Conclusion "
Together with `cancelCoprime` this gives the boss of this world: a prime dividing a product
divides a factor. Before that, one more tool: every number above `1` has a prime factor.
"

NewTactic exfalso by_contra
NewTheorem Nat.Prime.eq_one_or_self_of_dvd Nat.Prime.two_le
NewDefinition Nat.Prime
