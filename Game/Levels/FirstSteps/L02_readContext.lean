import Game.Levels.FirstSteps.L01_firstReflection

World "FirstSteps"
Level 2
Title "A hypothesis is a value"

Introduction "
Now the context has three lines: two numbers `a` and `b`, and a line `h : a = b`.
A line whose right-hand side is a statement is a **hypothesis**: `h` is a *proof* of
`a = b`, and the goal asks for exactly that.

`exact` hands the goal a term of the required type. A hypothesis is such a term.

Try the wrong thing first on purpose: type `exact n` and press Enter. There is no `n`
in the context, so Lean reports `unknown identifier 'n'` under your move. Nothing is lost:
the step is marked red, the goal is unchanged. Use the **edit** control on the failed step
(or just delete it) and type the move with the name that *is* in the context.
"

/-- Given `a = b`, conclude `a = b`. -/
TheoremDoc NTGame.readContext as "readContext" in "Proved here"

namespace NTGame

/-- If $a = b$ then $a = b$: a hypothesis is a value of the type it states. -/
Statement readContext (a b : ℕ) (h : a = b) : a = b := by
  Hint "The context contains `{h} : a = b` and the goal is `a = b`. Type `exact {h}`."
  exact h

end NTGame


Conclusion "
`exact h` closed the goal because `h` *is* a proof of `a = b`.

Two things to keep: the names in the context are the only names you may use, and a wrong
name is an ordinary, recoverable mistake: read the message, edit the step, submit again.
Hypothesis names are never fixed by the game; whatever the box shows is what you type.
"

NewTactic exact
