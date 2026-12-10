import Game.Levels.Euclid
import Game.Doc.EscapeCards

World "Escape"
Level 1
Title "Everything up to n divides n!"

Introduction "
`Nat.factorial n` (shown as `n.factorial`) is `1 * 2 * ⋯ * n`, with `Nat.factorial 0 = 1` and
the recursion `Nat.factorial (n + 1) = (n + 1) * Nat.factorial n` (card `Nat.factorial_succ`).
Every `d` with `0 < d ≤ n` divides `n!`.

This is **ordinary induction** on `n`, the plain form of the strong induction you used for
Bézout:

    induction n with
    | zero => …
    | succ n ih => …

In the `zero` case `d ≤ 0` contradicts `0 < d`. In the `succ` case the hypothesis is
`h : d ≤ n + 1` and `ih : d ≤ n → d ∣ Nat.factorial n`. Rewrite the goal with
`Nat.factorial_succ`, then split with `by_cases hdn : d = n + 1`: if `d = n + 1` the witness
is `Nat.factorial n`; otherwise `d ≤ n`, and the old witness `k` gives the new one `(n + 1) * k`.
"

/-- `0 < d ≤ n` implies `d ∣ n!`. -/
TheoremDoc NTGame.inFactorial as "inFactorial" in "Proved here"

namespace NTGame

/-- Every positive number up to `n` divides `n!`. -/
Statement inFactorial (d n : ℕ) (hd : 0 < d) (h : d ≤ n) : d ∣ Nat.factorial n := by
  Hint "Start `induction n with` and, on the next lines (Shift+Enter), `| zero => …` and
  `| succ n ih => …`. You can also give the two cases as bullets after `induction n with`
  is written in one go; see the template on the `induction` card."
  induction n with
  | zero =>
    Hint "`{h} : {d} ≤ 0` and `{hd} : 0 < {d}` cannot both hold: `exfalso` then `omega`."
    exfalso
    omega
  | succ n ih =>
    Hint "Rewrite the factorial of `{n} + 1`: `rw [Nat.factorial_succ]`."
    rw [Nat.factorial_succ]
    Hint "Split on whether `{d} = {n} + 1`: `by_cases hdn : {d} = {n} + 1`."
    by_cases hdn : d = n + 1
    · Hint "Substitute with `rw [{hdn}]`; the goal becomes `{n} + 1 ∣ ({n} + 1) * Nat.factorial {n}`,
      whose witness is `Nat.factorial {n}`: `exact ⟨Nat.factorial {n}, rfl⟩`."
      rw [hdn]
      exact ⟨Nat.factorial n, rfl⟩
    · Hint "Now `{d} ≤ {n}` (`omega` from `{h}` and `{hdn}`), so `{ih}` applies: unpack its witness
      `k` and offer `({n} + 1) * k`."
      Hint (hidden := true) "`obtain ⟨k, hk⟩ := {ih} (by omega)`, then
      `exact ⟨({n} + 1) * k, by rw [hk]; ring⟩`."
      obtain ⟨k, hk⟩ := ih (by omega)
      exact ⟨(n + 1) * k, by rw [hk]; ring⟩

end NTGame

Conclusion "
`inFactorial` is the first half of Euclid's escape: `n!` is a common multiple of everything
up to `n`. The library has `Nat.dvd_factorial` for this; you now have your own.
"

NewTheorem Nat.factorial_succ
NewDefinition Nat.factorial
