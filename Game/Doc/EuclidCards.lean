import GameApi
import Game.Lib.EuclidTools
import Game.Lib.CastOrder

/-! Cards introduced in World 3 (Euclid's engine). -/

/--
**Library.** `Nat.gcd a b` is the greatest common divisor of two natural numbers, with
`Nat.gcd 0 0 = 0`. The game never computes it by hand: it is used only through its
universal property (it divides both numbers, and every common divisor divides it).

**Example.** `Nat.gcd 12 18 = 6`; `Nat.gcd 0 7 = 7`.
-/
DefinitionDoc Nat.gcd as "Nat.gcd" in "Divisibility"

/--
**Definition.** `a.Coprime b` (also written `Nat.Coprime a b`) means `Nat.gcd a b = 1`, by
definition. So a hypothesis `h : a.Coprime b` can be used as the equation `Nat.gcd a b = 1`
(for instance `have h1 : Nat.gcd a b = 1 := h`), and a goal `a.Coprime b` is closed by a proof
of `Nat.gcd a b = 1`.

**Example.** `Nat.Coprime 8 15` holds; `Nat.Coprime 6 9` does not (gcd `3`).
-/
DefinitionDoc Nat.Coprime as "Nat.Coprime" in "Divisibility"

/--
**Library.** `Nat.gcd_dvd_left a b : Nat.gcd a b ∣ a`: the gcd divides the first number.

**Example.** `Nat.gcd_dvd_left 12 18 : Nat.gcd 12 18 ∣ 12`.
-/
TheoremDoc Nat.gcd_dvd_left as "Nat.gcd_dvd_left" in "Library"

/--
**Library.** `Nat.gcd_dvd_right a b : Nat.gcd a b ∣ b`: the gcd divides the second number.

**Example.** `Nat.gcd_dvd_right 12 18 : Nat.gcd 12 18 ∣ 18`.
-/
TheoremDoc Nat.gcd_dvd_right as "Nat.gcd_dvd_right" in "Library"

/--
**Library.** `Nat.dvd_gcd : k ∣ m → k ∣ n → k ∣ Nat.gcd m n`: a common divisor divides the
gcd. The arguments `k m n` are implicit; give the two divisibility proofs.

**Example.** With `h1 : 3 ∣ 12` and `h2 : 3 ∣ 18`, `Nat.dvd_gcd h1 h2 : 3 ∣ Nat.gcd 12 18`.
-/
TheoremDoc Nat.dvd_gcd as "Nat.dvd_gcd" in "Library"

/--
**Library.** `Nat.gcd_rec a b : Nat.gcd a b = Nat.gcd (b % a) a`: one step of Euclid's
algorithm. Replacing `(a, b)` by `(b % a, a)` keeps the gcd and makes the first number
smaller (when `a > 0`).

**Example.** `Nat.gcd 12 18 = Nat.gcd (18 % 12) 12 = Nat.gcd 6 12`.
-/
TheoremDoc Nat.gcd_rec as "Nat.gcd_rec" in "Library"

/--
**Library.** `Nat.gcd_zero_left b : Nat.gcd 0 b = b`.

**Example.** `Nat.gcd 0 7 = 7`.
-/
TheoremDoc Nat.gcd_zero_left as "Nat.gcd_zero_left" in "Library"

/--
**Library.** `Nat.mod_lt b (h : 0 < a) : b % a < a`: the remainder is smaller than the
divisor. (The implicit modulus is read off from the goal.)

**Example.** `Nat.mod_lt 18 (by omega) : 18 % 12 < 12`.
-/
TheoremDoc Nat.mod_lt as "Nat.mod_lt" in "Library"

/--
**Library.** `divModCast a b : (b : ℤ) = ((b / a : ℕ) : ℤ) * (a : ℤ) + ((b % a : ℕ) : ℤ)`:
division with remainder, already cast to the integers, in the shape `b = q * a + r` that
the coefficient update expects.

**Example.** For `a = 5`, `b = 18`: `18 = 3 * 5 + 3`.
-/
TheoremDoc NTGame.divModCast as "divModCast" in "Library"

/--
**Library.** `natCast_one_eq : ((1 : ℕ) : ℤ) = 1`: the cast of the natural number one is the
integer one. Use it with `rw` when a `↑1` appears.

**Example.** `rw [natCast_one_eq] at h` turns `h : ↑1 = s * ↑a + t * ↑b` into `h : 1 = …`.
-/
TheoremDoc NTGame.natCast_one_eq as "natCast_one_eq" in "Library"

/--
**Library.** `Nat.Prime.eq_one_or_self_of_dvd hp m (h : m ∣ p) : m = 1 ∨ m = p`: the only
divisors of a prime are `1` and itself. This is the *definition* of primality used by the
game (`2 ≤ p` and no divisor strictly between `1` and `p`).

**Example.** With `hp : Nat.Prime 7` and `h : m ∣ 7`, `hp.eq_one_or_self_of_dvd m h` or
`Nat.Prime.eq_one_or_self_of_dvd hp m h` gives `m = 1 ∨ m = 7`.
-/
TheoremDoc Nat.Prime.eq_one_or_self_of_dvd as "Nat.Prime.eq_one_or_self_of_dvd" in "Library"

/--
**Library.** `Nat.prime_def_lt' : Nat.Prime p ↔ 2 ≤ p ∧ ∀ m, 2 ≤ m → m < p → ¬m ∣ p`: a number
is prime exactly when it is at least `2` and has no divisor `m` with `2 ≤ m < p`.

**Example.** `rw [Nat.prime_def_lt']` turns the goal `Nat.Prime d` into
`2 ≤ d ∧ ∀ m, 2 ≤ m → m < d → ¬m ∣ d`.
-/
TheoremDoc Nat.prime_def_lt' as "Nat.prime_def_lt'" in "Library"

/--
**Library.** `Nat.find h`, for `h : ∃ n, P n`, is the **least** natural number satisfying `P`
(a value, not a theorem). Its two properties are `Nat.find_spec h : P (Nat.find h)` and
`Nat.find_min' h (hm : P m) : Nat.find h ≤ m`.

**Example.** For `h : ∃ n, 10 < n ∧ 3 ∣ n`, `Nat.find h = 12`.
-/
DefinitionDoc Nat.find as "Nat.find" in "Witnesses"

/--
**Library.** `Nat.find_spec h : P (Nat.find h)`: the least witness satisfies the property.

**Example.** For `h : ∃ n, 10 < n ∧ 3 ∣ n`, `Nat.find_spec h : 10 < Nat.find h ∧ 3 ∣ Nat.find h`.
-/
TheoremDoc Nat.find_spec as "Nat.find_spec" in "Library"

/--
**Library.** `Nat.find_min' h (hm : P m) : Nat.find h ≤ m`: every witness is at least the least
one. Combined with a strict bound `m < Nat.find h` this gives a contradiction (`omega`).

**Example.** For `h : ∃ n, 10 < n ∧ 3 ∣ n` and `hm : 10 < 15 ∧ 3 ∣ 15`, `Nat.find_min' h hm :
Nat.find h ≤ 15`.
-/
TheoremDoc Nat.find_min' as "Nat.find_min'" in "Library"

/--
**Library.** `Nat.strong_induction_on n h` proves `P n` by *strong induction*: from the
assumption that `P m` holds for every `m < n`, prove `P n`. Used through
`induction a using Nat.strong_induction_on generalizing b with | h a ih => …`, where `ih` is
the hypothesis `∀ m < a, ∀ b, P m b`.

**Example.** Any statement about `a` that follows from the same statement for `b % a < a`.
-/
TheoremDoc Nat.strong_induction_on as "Nat.strong_induction_on" in "Library"

/--
`induction a using Nat.strong_induction_on generalizing b with | h a ih => …` starts a
strong induction on `a`: inside the case you may assume `ih : ∀ m, m < a → ∀ b, …` (the
statement for every smaller `m` and every `b`) and must prove the statement for `a`.
`generalizing b` is what makes the induction hypothesis apply to *any* `b`.

**Example.** To prove `∀ b, Nat.gcd a b ∣ a` by strong induction on `a`, the case `a` may
use the claim for `b % a`, which is smaller than `a` when `a > 0`.
-/
TacticDoc induction in "Logic" insert "induction $+ using Nat.strong_induction_on generalizing $+ with\n| ind $+ ih => $+"


/--
`exfalso` replaces the current goal by `False`. Use it when the hypotheses contradict each
other: afterwards, applying a negated hypothesis `hn : ¬P` to a proof of `P` closes the goal
(`exact hn hp`), because `¬P` means `P → False`.

**Example.** With `h3 : p ∣ a` and `ha : ¬p ∣ a` in the context, `exfalso` then `exact ha h3`.
-/
TacticDoc exfalso in "Logic" insert "exfalso"

/--
**Library.** `NTGame.natCast_dvd_natCast_iff a b : (a : ℤ) ∣ (b : ℤ) ↔ a ∣ b`. Divisibility
of natural numbers is the same before and after casting them into `ℤ`; use `Iff.mp` to
come back to `ℕ` and `Iff.mpr` to go to `ℤ`.

**Example.** From `h : 3 ∣ 12` on `ℕ`, `Iff.mpr (natCast_dvd_natCast_iff 3 12) h` is a proof
of `(3 : ℤ) ∣ (12 : ℤ)`.
-/
TheoremDoc NTGame.natCast_dvd_natCast_iff as "natCast_dvd_natCast_iff" in "Library"

/--
**Library.** `NTGame.natCast_mul_eq a b : ((a * b : ℕ) : ℤ) = (a : ℤ) * (b : ℤ)`: the cast
of a product is the product of the casts. Use it with `rw` to split `↑(a * b)` into
`↑a * ↑b` (or `rw [← natCast_mul_eq]` to merge them).

**Example.** `rw [natCast_mul_eq] at h` turns `h : ↑(2 * k) = m` into `h : ↑2 * ↑k = m`.
-/
TheoremDoc NTGame.natCast_mul_eq as "natCast_mul_eq" in "Library"

/--
**Prime numbers.** `Nat.Prime p` says `2 ≤ p` and the only divisors of `p` are `1` and `p`.
The cards you get to use it: `Nat.Prime.eq_one_or_self_of_dvd` (what a divisor of a prime
can be) and `Nat.prime_def_lt'` (how to *prove* that a number is prime).

**Example.** `Nat.Prime 7` holds; `Nat.Prime 6` fails because `2 ∣ 6` with `2 ≠ 1`, `2 ≠ 6`.
-/
DefinitionDoc Nat.Prime as "Nat.Prime" in "Divisibility"

/--
**Library.** `Nat.mod_add_div b a : b % a + a * (b / a) = b`: division with remainder in `ℕ`
(the uncast form of `divModCast`).

**Example.** `Nat.mod_add_div 17 5 : 17 % 5 + 5 * (17 / 5) = 17`, i.e. `2 + 5 * 3 = 17`.
-/
TheoremDoc Nat.mod_add_div as "Nat.mod_add_div" in "Library"

/--
**Library.** `Nat.Prime.two_le hp : 2 ≤ p` for `hp : p.Prime` (also `hp.two_le`): primes are
at least `2`.

**Example.** With `hp : p.Prime`, `have h2 := Nat.Prime.two_le hp` then `omega` proves `0 < p`.
-/
TheoremDoc Nat.Prime.two_le as "Nat.Prime.two_le" in "Library"

/--
`push_cast` moves casts (`↑`, `(n : ℤ)`) inwards through `+`, `*`, `-` and `=`, so that
`((a * b : ℕ) : ℤ)` becomes `(a : ℤ) * (b : ℤ)`. Use it after `rw` has produced a cast of a
compound expression, or at a hypothesis with `push_cast at h`.

**Example.** From `h : ((a * b : ℕ) : ℤ) = c` the step `push_cast at h` gives `h : (a : ℤ) * (b : ℤ) = c`.
-/
TacticDoc push_cast in "Logic" insert "push_cast"

/--
`let x : T := e` names the term `e` as `x` inside the proof; the goal and later hypotheses may
mention `x`, and Lean still knows that `x` *is* `e` (so `rfl`, `exact` and `omega` see through it).

**Example.** `let q : ℤ := ((b / a : ℕ) : ℤ)` then `refine ⟨v - u * q, u, ?_⟩`.
-/
TacticDoc «let» in "Logic" insert "let $+ : $+ := $+"

/--
`by_contra h` proves a goal `P` by assuming its negation `h : ¬ P` and deriving `False`.

**Example.** On the goal `p ∣ a`, `by_contra hc` adds `hc : ¬ p ∣ a` and asks for `False`.
-/
TacticDoc by_contra in "Logic" insert "by_contra $+"

/--
**Library.** `NTGame.natCast_add_eq a b : ((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ)`: the cast of a
sum is the sum of the casts (`rw [natCast_add_eq]` splits `↑(a + b)`).

**Example.** `rw [natCast_add_eq] at h` turns `h : ↑(x + 1) = y` into `h : ↑x + ↑1 = y`.
-/
TheoremDoc NTGame.natCast_add_eq as "natCast_add_eq" in "Library"

/--
**Library.** `NTGame.natCast_inj_iff a b : (a : ℤ) = (b : ℤ) ↔ a = b`: two naturals are equal
exactly when their casts to `ℤ` are. `Iff.mp` brings an equation back to `ℕ`, `Iff.mpr`
sends it to `ℤ`.

**Example.** `apply (natCast_inj_iff _ _).mp` turns the goal `m = n` into `(m : ℤ) = (n : ℤ)`,
where `ring` can work with subtraction.
-/
TheoremDoc NTGame.natCast_inj_iff as "natCast_inj_iff" in "Library"
