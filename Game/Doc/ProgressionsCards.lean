import GameApi
import Game.Lib.ProgressionsTools

/-! # `Game.Doc.ProgressionsCards`: world-local cards for W6 (`Progressions`).

Documents the `UnboundedClass` definition and the small **Library** cards introduced in W6.
Never duplicates global docs or W1–W5 cards.
-/

/--
**Unbounded prime class (`UnboundedClass q c`).** Defined as:

    UnboundedClass q c   means   ∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ p % q = c

That is, beyond every bound `n` there is a prime `p` with remainder `c` modulo `q`.
An unbounded subset of `ℕ` is automatically infinite (by the W4.5 corollary).

**Example.** To prove `UnboundedClass 4 3`, start with `intro n` and exhibit a prime `p > n`
with `p % 4 = 3`.
-/
DefinitionDoc NTGame.UnboundedClass as "UnboundedClass" in "Progressions"

/--
**Library.** `Nat.mul_mod a b q : (a * b) % q = (a % q * (b % q)) % q`.
The remainder of a product modulo `q` depends only on the remainders of its two factors.

**Example.** `rw [Nat.mul_mod]` turns `(x * y) % 4` into `(x % 4 * (y % 4)) % 4`.
-/
TheoremDoc Nat.mul_mod as "Nat.mul_mod" in "Library"

/--
**Library.** `mod_four_cases x : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3`.
Enumerates the four possible remainders of a natural number modulo `4`.

**Example.** `rcases mod_four_cases a with h0 | h1 | h2 | h3` splits a goal into the four
residue classes of `a` modulo `4`.
-/
TheoremDoc NTGame.mod_four_cases as "mod_four_cases" in "Library"

/--
**Library.** `mod_six_cases x : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5`.
Enumerates the six possible remainders of a natural number modulo `6`.

**Example.** `rcases mod_six_cases a with h0 | h1 | h2 | h3 | h4 | h5` splits a goal into the
six residue classes of `a` modulo `6`.
-/
TheoremDoc NTGame.mod_six_cases as "mod_six_cases" in "Library"

/--
**Library.** `Nat.mul_le_mul_right c h : a ≤ b → a * c ≤ b * c`.
Multiplying both sides of a natural-number inequality on the right preserves `≤`.

**Example.** From `hp : 2 ≤ p`, `Nat.mul_le_mul_right b hp` proves `2 * b ≤ p * b`.
-/
TheoremDoc Nat.mul_le_mul_right as "Nat.mul_le_mul_right" in "Library"

/--
**Library.** `Nat.mul_le_mul h1 h2 : a ≤ b → c ≤ d → a * c ≤ b * d`.
Multiplying two natural-number inequalities term-by-term preserves `≤`.

**Example.** From `hq : 4 ≤ q` and `hf : 1 ≤ Nat.factorial n`, `Nat.mul_le_mul hq hf` proves
`4 * 1 ≤ q * Nat.factorial n`.
-/
TheoremDoc Nat.mul_le_mul as "Nat.mul_le_mul" in "Library"
