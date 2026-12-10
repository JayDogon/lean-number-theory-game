import Game.Levels.FirstSteps.L03_openArrow

World "FirstSteps"
Level 4
Title "Work backwards"

Introduction "
Now the context holds an implication `f : P → R` and a proof `h : P`, and the goal is
`R`. You have the right implication, you just have to apply it.

`apply f` reasons **backwards**: to prove `R` it suffices to prove `P`, because `f`
turns any proof of `P` into a proof of `R`. After `apply f` the goal is `P`. Then close
it.

Lean also reads forwards: `f h` is `f` applied to `h`, written by juxtaposition without
parentheses, and is already a proof of `R`. So `exact f h` closes the level in one move.
Try both ways; the second one appears again and again in later worlds.
"

/-- From `f : P → R` and `h : P`, conclude `R`. A one-move version is `exact f h`. -/
TheoremDoc NTGame.workBackward as "workBackward" in "Proved here"

namespace NTGame

/-- From `P → R` and `P`, conclude `R`. -/
Statement workBackward (P R : Prop) (f : P → R) (h : P) : R := by
  Hint "Which hypothesis has the goal as its right-hand side? `apply` it: the goal becomes
  its left-hand side. (Or use it forwards: `exact {f} {h}`.)"
  Branch
    exact f h
  apply f
  Hint "The goal is now `P`, and `{h}` is a proof of `P`."
  Hint (hidden := true) "Type `exact {h}`."
  exact h

end NTGame


Conclusion "
`apply f` changed the goal from `R` to `P`: Lean looked at the *conclusion* of `f`,
matched it with the goal, and asked you for the *hypothesis* of `f` instead.

`exact f h` does the same in one step, reading `f h` as a function application. Both are
fine. When you know the whole term, use `exact`; when you only know which implication
you want, `apply` it and read the new goal.
"

NewTactic apply
