import Game.Levels.FirstSteps.L02_readContext

World "FirstSteps"
Level 3
Title "Open an arrow"

Introduction "
`P : Prop` says that `P` is a **proposition**: a statement that may have a proof. The goal
`P → P` is an implication, *if `P` then `P`*. Nothing is assumed yet: the context has only
`P` itself, not a proof of it.

To prove an implication you **assume** its left side and prove its right side. The move
is `intro h`: it moves the left side of the arrow into the context as a new hypothesis
named `h` (any name works) and leaves the right side as the goal.

Type `intro h` and watch the display change *before* you finish: the goal line
`⊢ P → P` becomes `h : P` above the line and `⊢ P` below it. Then finish as in the last
level.
"

/-- For any proposition `P`, `P → P`. -/
TheoremDoc NTGame.openArrow as "openArrow" in "Proved here"

namespace NTGame

/-- Every proposition implies itself. -/
Statement openArrow (P : Prop) : P → P := by
  Hint "The goal is an implication. `intro h` assumes its left side under the name `h`."
  intro h
  Hint "Now `{h} : P` is a hypothesis and the goal is `P`. Which earlier move closes a goal
  that is literally a hypothesis?"
  Hint (hidden := true) "Type `exact {h}`."
  exact h

end NTGame


Conclusion "
Two moves: `intro h` turned the arrow into a hypothesis, `exact h` used it.

The same proof written as a single ordinary Lean term is `fun h => h`: a function that
takes a proof `h` of `P` and returns it. That is what an implication *is* in Lean, a
function from proofs to proofs. The level could also be closed by `exact fun h => h`.
Tactics such as `intro` build that function for you one step at a time; the keyword `by`
on the statement line is what switched Lean into this step-by-step mode.
"

NewTactic intro
