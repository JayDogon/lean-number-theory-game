import Game.Levels.FirstSteps.L05_changeLabel
import Mathlib.Tactic.Use

World "FirstSteps"
Level 6
Title "Boss: build a witness"

Introduction "
`a ∣ b` reads *`a` divides `b`*. It is **not** division; it is the statement that `b` is a
multiple of `a`. In this game it is defined as

    a ∣ b   means   ∃ t, b = a * t

a **witness** `t` together with a **certificate** that `b = a * t`. Type `\\mid` for `∣`
(or click the symbol in the goal to copy it). The ordinary slash `/` is a different
operation.

A proof of an existential statement is a pair written with angle brackets (type `\\<` and
`\\>`, or `\\langle`, `\\rangle`): the witness first, the certificate second. For example,
`⟨2, rfl⟩` proves `∃ t, 6 = 3 * t`, since `6 = 3 * 2` holds by computation. `exact` hands
the goal such a pair.

Two other ways to build it: `use` supplies only the witness and then tries to find the
certificate among your hypotheses on its own; `refine ⟨_, ?_⟩` supplies the witness and
leaves the certificate as a new goal. `?_` is a *hole*: a temporary subgoal, never a
finished answer.

Read the context: which number is the witness here, and which hypothesis is the
certificate?
"

/-- If `b = a * k` then `a ∣ b`: a divisibility is a witness plus a certificate. -/
TheoremDoc NTGame.packDivisor as "packDivisor" in "Proved here"

namespace NTGame

/-- If `b = a * k` then `a ∣ b`. -/
Statement packDivisor (a b k : ℕ) (h : b = a * k) : a ∣ b := by
  Hint "The goal unfolds to `∃ t, {b} = {a} * t`. The witness is the number `t` that makes
  `{b} = {a} * t` true; the context already contains an equation of that shape."
  Hint (hidden := true) "The witness is `{k}` and `{h}` certifies `{b} = {a} * {k}`. Type
  `exact ⟨{k}, {h}⟩`, or `use {k}`, or `refine ⟨{k}, ?_⟩` and then `exact {h}`."
  Branch
    use k
  Branch
    refine ⟨k, ?_⟩
    Hint "Only the certificate is left: `{b} = {a} * {k}`."
    exact h
  exact ⟨k, h⟩

end NTGame


Conclusion "
Witness first, certificate second. That pattern is the whole of **First steps**: a goal
is a type, a proof is a term of that type, and a divisibility is a pair.

Keep this in mind for the next world, where you will *take apart* a hypothesis `a ∣ b`
into its witness and certificate instead of building one.
"

NewTactic use refine
NewDefinition Dvd
