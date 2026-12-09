import Game.Metadata

World "FirstSteps"
Level 1
Title "The same on both sides"

Introduction "
Look at the box on the right.

* `n : ℕ` is the **context**: it says that `n` is a natural number. Read `:` as *is a*.
* `⊢ n = n` is the **goal**: what you are asked to prove. Read `⊢` as *we must show*.

The two sides of `n = n` are literally the same, so no reasoning is needed. The move that
closes such a goal is called `rfl` (for *reflexivity*).

**Click the input box at the bottom, type `rfl`, and press Enter.**

When a move closes the last goal the goal list becomes empty, the level shows a check mark,
and a **Next** control appears. That is the whole loop of the game: read the goal, type one
move, read the new goal.
"

/-- The first level's theorem: for every natural number `n`, `n = n`. In later levels it is
listed as a card you have *proved*; use it with its argument, e.g. `firstReflection 7` is a
proof of `7 = 7`. -/
TheoremDoc NTGame.firstReflection as "firstReflection" in "Proved here"

namespace NTGame

/-- Every natural number $n$ satisfies $n = n$. -/
Statement firstReflection (n : ℕ) : n = n := by
  Hint "Type `rfl` into the box at the bottom and press Enter."
  rfl

end NTGame


Conclusion "
The goal list is empty: **proved**.

`rfl` closed `n = n` because both sides are *the same by definition*. It is not a search
for a proof: Lean only checks that the two sides compute to the same thing. On the next
level the two sides look different, and you will have to *say why* they are equal.

Your theorem is now a card called `firstReflection` in the inventory on the right. Every
level you clear becomes such a card.
"

NewTactic rfl
