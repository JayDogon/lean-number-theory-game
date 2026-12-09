import Game.Levels.Progressions.L02_minusFactor

World "Progressions"
Level 3
Title "Escaping below a minus-one factorial"

Introduction "
In World 4, every prime dividing `n! + 1` had to exceed `n`. Here we replace `+ 1` by `- 1`
and multiply by `q = 4` or `q = 6`: prove that any prime `p` dividing `q * n! - 1` must
satisfy `n < p`.

Because `-` on `ℕ` is truncated subtraction, **guard the subtraction first**: since
`0 < Nat.factorial n` (even at `n = 0` and `n = 1`!) and `4 ≤ q`, you have
`4 ≤ q * Nat.factorial n`, so `(q * Nat.factorial n - 1) + 1 = q * Nat.factorial n`.
Record that successor equality before asking `omega` to reason about `q * n! - 1`.

From there, the argument mirrors World 4's `factorialEscape`: if `p ≤ n`, then `p ∣ n!` by
`inFactorial`, hence `p ∣ q * n!` by `chainDivisor`, so `p` divides two consecutive numbers
`q * n! - 1` and `q * n!`, contradicting `avoidOne`. Notice that this uses the *other*
orientation of the two-sided `avoidOne` card from World 4!

One small inequality card is unlocked here: `Nat.mul_le_mul : a ≤ b → c ≤ d → a * c ≤ b * d`.
"

/-- For `q ∈ {4, 6}`, every prime dividing `q * n! - 1` exceeds `n`. -/
TheoremDoc NTGame.newMinusFactor as "newMinusFactor" in "Proved here"

namespace NTGame

/-- Every prime divisor of `q * n! - 1` (for `q = 4` or `q = 6`) is strictly greater than `n`. -/
Statement newMinusFactor (q n p : ℕ) (hq : q = 4 ∨ q = 6) (hp : p.Prime)
    (hd : p ∣ q * Nat.factorial n - 1) : n < p := by
  Hint "First guard the natural subtraction: use `Nat.factorial_pos {n}`, `{hq}`, and
  `Nat.mul_le_mul` to show `4 ≤ {q} * Nat.factorial {n}`, and record the successor equation
  `({q} * Nat.factorial {n} - 1) + 1 = {q} * Nat.factorial {n}`."
  Hint (hidden := true) "Write:
  ```lean
  have hfacpos : 0 < Nat.factorial {n} := Nat.factorial_pos {n}
  have hq4 : 4 ≤ {q} := by rcases {hq} with rfl | rfl <;> omega
  have hge4 : 4 * 1 ≤ {q} * Nat.factorial {n} := Nat.mul_le_mul hq4 hfacpos
  have hsucc : ({q} * Nat.factorial {n} - 1) + 1 = {q} * Nat.factorial {n} := by omega
  ```"
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hq4 : 4 ≤ q := by rcases hq with rfl | rfl <;> omega
  have hge4 : 4 * 1 ≤ q * Nat.factorial n := Nat.mul_le_mul hq4 hfacpos
  have hsucc : (q * Nat.factorial n - 1) + 1 = q * Nat.factorial n := by omega
  Hint "Now argue by contradiction (`by_contra hle`): if `{p} ≤ {n}`, then `{p}` divides
  `Nat.factorial {n}` (via `inFactorial`) and hence `{q} * Nat.factorial {n}` (via
  `chainDivisor`), contradicting `avoidOne`."
  Hint (hidden := true) "Finish with:
  ```lean
  by_contra hle
  have hp2 : 2 ≤ {p} := {hp}.two_le
  have hpfac : {p} ∣ Nat.factorial {n} := inFactorial {p} {n} (by omega) (by omega)
  have hpqfac : {p} ∣ {q} * Nat.factorial {n} :=
    chainDivisor {p} (Nat.factorial {n}) ({q} * Nat.factorial {n}) hpfac ⟨{q}, by rw [Nat.mul_comm]⟩
  have havoid := avoidOne {p} ({q} * Nat.factorial {n} - 1) ({q} * Nat.factorial {n}) {hp} {hd} hpqfac
  exact havoid.1 (by omega)
  ```"
  by_contra hle
  have hp2 : 2 ≤ p := hp.two_le
  have hpfac : p ∣ Nat.factorial n := inFactorial p n (by omega) (by omega)
  have hpqfac : p ∣ q * Nat.factorial n :=
    chainDivisor p (Nat.factorial n) (q * Nat.factorial n) hpfac ⟨q, by rw [Nat.mul_comm]⟩
  have havoid := avoidOne p (q * Nat.factorial n - 1) (q * Nat.factorial n) hp hd hpqfac
  exact havoid.1 (by omega)

end NTGame

Conclusion "
The guarded subtraction held even at `n = 0` (`4 * 0! - 1 = 3` and `6 * 0! - 1 = 5`) and
`n = 1`, and `avoidOne` handled the minus-one construction without needing to drop into `ℤ`
again.

Combine `minusFactor` (Level 2) with `newMinusFactor` (Level 3) in the next two levels to
prove unboundedness of the `3 mod 4` and `5 mod 6` prime classes.
"

NewTheorem Nat.mul_le_mul
