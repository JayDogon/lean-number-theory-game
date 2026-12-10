import Game.Levels.Escape.L02_avoidOne

World "Escape"
Level 3
Title "A prime factor of n! + 1 is larger than n"

Introduction "
Any prime `p` dividing `n! + 1` must be larger than `n`. Suppose not: then `p ≤ n`, so
`p ∣ n!` by `inFactorial` (primes are positive: `Nat.Prime.two_le`), and `p` would divide
the neighbours `n!` and `n! + 1` — exactly what `avoidOne` forbids.

Note what is **not** claimed: `n! + 1` itself need not be prime (`5! + 1 = 121 = 11 ^ 2`).
We only need *a* prime factor, which is why the previous world proved `primeFactor`.

Start with `by_cases hlt : n < p`; the first branch is the goal, the second yields the
contradiction via `inFactorial` and `avoidOne p (Nat.factorial n) (Nat.factorial n + 1)`.
"

/-- A prime dividing `n! + 1` exceeds `n`. -/
TheoremDoc NTGame.factorialEscape as "factorialEscape" in "Proved here"

namespace NTGame

/-- A prime dividing `n! + 1` is larger than `n`. -/
Statement factorialEscape (n p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.factorial n + 1) : n < p := by
  Hint "`by_cases hlt : n < p`."
  by_cases hlt : n < p
  · Hint "This is the goal: `exact {hlt}`."
    exact hlt
  · Hint "Now `{p} ≤ {n}` and `0 < {p}` (from `Nat.Prime.two_le {hp}`), so `inFactorial` gives
    `{p} ∣ Nat.factorial {n}`."
    Hint (hidden := true) "`have h2 := Nat.Prime.two_le {hp}`, then
    `have hpf : {p} ∣ Nat.factorial {n} := inFactorial {p} {n} (by omega) (by omega)`."
    have h2 := Nat.Prime.two_le hp
    have hpf : p ∣ Nat.factorial n := inFactorial p n (by omega) (by omega)
    Hint "`avoidOne {p} (Nat.factorial {n}) (Nat.factorial {n} + 1) {hp} {hpf} {hd}` says in
    particular `Nat.factorial {n} + 1 ≠ Nat.factorial {n} + 1`. Unpack it with `obtain` and
    feed it `rfl`."
    Hint (hidden := true) "`obtain ⟨h3, h4⟩ := avoidOne {p} (Nat.factorial {n}) (Nat.factorial {n} + 1) {hp} {hpf} {hd}`,
    then `exfalso` and `exact h3 rfl`."
    obtain ⟨h3, h4⟩ := avoidOne p (Nat.factorial n) (Nat.factorial n + 1) hp hpf hd
    exfalso
    exact h3 rfl

end NTGame

Conclusion "
Euclid's escape in one line: `n! + 1` has a prime factor, and that factor escapes every bound
`≤ n`. The next level packages it as *there is a prime beyond any `n`*.
"
