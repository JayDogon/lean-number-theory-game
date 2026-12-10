import GameApi
import Game.Lib.CastOrder

/-! World-local documentation cards for W2 (`Divisors`, levels 3–7).
Global docs (`Game/Doc/`) already provide `rfl`, `exact`, `intro`, `apply`, `rw`,
`use`, `refine`, `obtain`, `rcases`, `calc`, `have`, `Dvd`, `Nat.mul_comm`, and
`Nat.mul_assoc`; those are not duplicated here. -/

/--
`constructor` splits a goal built out of two pieces into two separate subgoals:
* for a conjunction `P ∧ Q`, it asks for `P` and then `Q`;
* for an equivalence `P ↔ Q`, it asks for `P → Q` and then `Q → P`.

Follow it with bullets `·` (type `\.` or copy `·`) so each subgoal stays isolated.

**Example.** On the goal `2 = 2 ∧ 3 = 3`, `constructor` creates two goals `2 = 2` and
`3 = 3`. You close them with:

    constructor
    · rfl
    · rfl
-/
TacticDoc constructor in "Logic" insert "constructor\n· $+\n· $+"

/--
`omega` decides linear arithmetic and discrete order statements over `ℕ` and `ℤ`,
including truncated natural subtraction when inequalities are in the context. It does not
solve nonlinear products of two unknowns or divisibility directly.

**Example.** With `h₁ : n < m` and `h₂ : m ≤ k`, `omega` closes `n + 1 ≤ k`.
-/
TacticDoc omega in "Logic" insert "omega"

/--
`ring` proves algebraic equalities that hold in every commutative ring (or semiring) by
expanding, regrouping, and cancelling sums and products. It does not inspect hypotheses or
handle truncated natural subtraction.

**Example.** For `x y : ℤ`, `ring` closes `(x + y) * (x - y) = x ^ 2 - y ^ 2`.
-/
TacticDoc ring in "Logic" insert "ring"

/--
`left` proves a disjunction `P ∨ Q` by choosing to prove the left-hand statement `P`.

**Example.** On the goal `4 = 4 ∨ 4 = 5`, `left` changes the goal to `4 = 4`, which `rfl`
closes.
-/
TacticDoc left in "Logic" insert "left"

/--
`right` proves a disjunction `P ∨ Q` by choosing to prove the right-hand statement `Q`.

**Example.** On the goal `4 = 5 ∨ 5 = 5`, `right` changes the goal to `5 = 5`, which `rfl`
closes.
-/
TacticDoc right in "Logic" insert "right"

/--
`by_cases h : P` splits the current goal into two subgoals: one with `h : P` added to the
context, and one with `h : ¬ P`. Use bullets `·` to handle each branch cleanly.

**Example.** `by_cases h : n = 0` produces a branch assuming `h : n = 0` and a branch
assuming `h : ¬ n = 0` (also displayed as `n ≠ 0`).
-/
TacticDoc by_cases in "Logic" insert "by_cases $+ : $+"

/--
`linarith` combines *given* linear inequalities and equalities over ordered rings or
semirings to prove a linear inequality (or derive a contradiction). It does not cancel
unknown products, solve divisibility, or handle truncated natural subtraction: supply any
nonlinear bound as a hypothesis first.

**Example.** With `h₁ : x ≤ y` and `h₂ : y + 2 ≤ z` on `ℤ`, `linarith` closes `x < z`.
-/
TacticDoc linarith in "Logic" insert "linarith"

/--
**Natural absolute value.** For an integer `a : ℤ`, `a.natAbs : ℕ` (written `Int.natAbs a`)
is its magnitude as a natural number: `(3 : ℤ).natAbs = 3` and `(-3 : ℤ).natAbs = 3`.

**Example.** `(-7 : ℤ).natAbs` computes to `7 : ℕ`.
-/
DefinitionDoc Int.natAbs as "Int.natAbs" in "Divisibility"

/--
**Library.** `NTGame.natCast_sub_eq a b h : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ)` when
`h : b ≤ a`. Natural subtraction commutes with casting into `ℤ` *only* under the guard
`b ≤ a`; without it, `(2 - 5 : ℕ) = 0` whereas `(2 : ℤ) - (5 : ℤ) = -3`.

**Example.** With `h : 3 ≤ n`, `rw [NTGame.natCast_sub_eq n 3 h]` turns `((n - 3 : ℕ) : ℤ)`
into `(n : ℤ) - 3`.
-/
TheoremDoc NTGame.natCast_sub_eq as "natCast_sub_eq" in "Library"

/--
**Library.** `Nat.eq_one_of_mul_eq_one_right h : m = 1` from `h : m * n = 1` on `ℕ`.
In the natural numbers, the only way a product can equal `1` is if both factors are `1`.

**Example.** With `h : x * y = 1`, `exact Nat.eq_one_of_mul_eq_one_right h` closes `x = 1`.
-/
TheoremDoc Nat.eq_one_of_mul_eq_one_right as "Nat.eq_one_of_mul_eq_one_right" in "Library"

/--
**Library.** `Iff.mp h : P → Q` extracts the forward implication from an equivalence
`h : P ↔ Q` (also written `h.mp`).

**Example.** Given `h : a = 0 ↔ b = 0` and `ha : a = 0`, `Iff.mp h ha` is a proof of
`b = 0`.
-/
TheoremDoc Iff.mp as "Iff.mp" in "Library"

/--
**Library.** `Iff.mpr h : Q → P` extracts the backward implication from an equivalence
`h : P ↔ Q` (also written `h.mpr`).

**Example.** Given `h : a = 0 ↔ b = 0` and `hb : b = 0`, `Iff.mpr h hb` is a proof of
`a = 0`.
-/
TheoremDoc Iff.mpr as "Iff.mpr" in "Library"

/--
**Library.** `Int.natAbs_mul a b : (a * b).natAbs = a.natAbs * b.natAbs`: the natural
absolute value of a product of integers is the product of their natural absolute values.

**Example.** `((-2) * 5 : ℤ).natAbs = (-2 : ℤ).natAbs * (5 : ℤ).natAbs`.
-/
TheoremDoc Int.natAbs_mul as "Int.natAbs_mul" in "Library"

/--
**Library.** `Int.natAbs_eq a : a = ↑a.natAbs ∨ a = -↑a.natAbs`: every integer is either
its own natural absolute value or the negation of it. Use with `rcases Int.natAbs_eq a
with hpos | hneg`.

**Example.** For `x : ℤ`, `rcases Int.natAbs_eq x with h | h` splits into `x = ↑x.natAbs`
and `x = -↑x.natAbs`.
-/
TheoremDoc Int.natAbs_eq as "Int.natAbs_eq" in "Library"

/--
**Library.** `Nat.mul_le_mul_left k h : k * n ≤ k * m` from `h : n ≤ m` on `ℕ`.
Multiplying both sides of a natural inequality on the left by any natural number `k`
preserves `≤`.

**Example.** From `h : 2 ≤ n`, `Nat.mul_le_mul_left 5 h` gives `5 * 2 ≤ 5 * n`.
-/
TheoremDoc Nat.mul_le_mul_left as "Nat.mul_le_mul_left" in "Library"

/--
**Library.** `le_trans h₁ h₂ : a ≤ c` from `h₁ : a ≤ b` and `h₂ : b ≤ c`: transitivity of
`≤` on any ordered type (`ℕ`, `ℤ`, …).

**Example.** From `h₁ : 1 ≤ m` and `h₂ : m ≤ n`, `exact le_trans h₁ h₂` closes `1 ≤ n`.
-/
TheoremDoc le_trans as "le_trans" in "Library"
