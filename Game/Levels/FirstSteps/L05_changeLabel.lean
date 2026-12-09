import Game.Levels.FirstSteps.L04_workBackward

World "FirstSteps"
Level 5
Title "Rewrite with an equation"

Introduction "
The context says `h : a = b` and `k : b = c`; the goal is `a = c`. No hypothesis matches
the goal exactly, so `exact` alone cannot finish.

`rw [h]` **rewrites** the goal with the equation `h`: every `a` in the goal is replaced by
`b`, turning `⊢ a = c` into `⊢ b = c`. The square brackets hold a list of equations to use
in turn. Direction matters: `rw [h]` replaces the *left* side of `h` by its *right* side;
`rw [← h]` goes the other way (type `\\l` for `←`, or copy it from this text).

After a rewrite, `rw` tries `rfl` on its own, so a goal of the form `x = x` closes without a
further move. If the equation you rewrote with was the wrong one, the goal simply looks
different; that is not evidence that anything is false. Rewrite the other way, or edit the
step.
"

/-- From `a = b` and `b = c`, conclude `a = c`: rewrite with one and close with the other. -/
TheoremDoc NTGame.changeLabel as "changeLabel" in "Proved here"

namespace NTGame

/-- From `a = b` and `b = c`, conclude `a = c`. -/
Statement changeLabel (a b c : ℕ) (h : a = b) (k : b = c) : a = c := by
  Hint "Replace `{a}` in the goal using `{h}`: type `rw [{h}]`. (Rewriting with `{k}` from
  right to left, `rw [← {k}]`, also works.)"
  Branch
    rw [← k]
    Hint "The goal is `{a} = {b}`, which is exactly `{h}`."
    exact h
  Branch
    rw [h, k]
  Branch
    exact Eq.trans h k
  Branch
    rw [Eq.symm k]
    Hint "Rewriting with the reversed equation turned the goal into `{a} = {b}`, which is
    exactly `{h}`."
    exact h
  rw [h]
  Hint "After the rewrite the goal reads `{b} = {c}`. That is exactly `{k}`."
  Hint (hidden := true) "Type `exact {k}`. You could also have done both rewrites at once:
  `rw [{h}, {k}]` closes the goal by `rfl`."
  exact k

end NTGame


Conclusion "
`rw [h]` changed every `a` into `b`; `exact k` finished. `rw [h, k]` would have rewritten
twice and closed the goal `c = c` by itself.

Rewriting is the main way of using an equation. It works at a hypothesis as well: `rw [h]
at k` would change `k` instead of the goal. You will mostly need the goal form.

There is a second way to look at this level. `rw [h]` *rewrites the goal*; `Eq.trans h k`
(also written `h.trans k`) *composes the two equality proofs* `a = b` and `b = c` into one
proof of `a = c`, which `exact` hands over directly. Both are honest constructions from your
hypotheses: rewriting is the everyday tool, composing is handy when the equations you need are
already in the context.

An equation can also be turned around: from `h : a = b`, `h.symm` (spelled in full,
`Eq.symm h`) is a proof of `b = a`. So `rw [k.symm]` is another way of writing `rw [← k]`,
and `exact h.symm` closes a goal `b = a`. The `Eq.symm` and `Eq.trans` cards are now in your
inventory; they are basic building blocks you may use anywhere, never shortcuts.
"

NewTactic rw
NewTheorem Eq.symm Eq.trans
