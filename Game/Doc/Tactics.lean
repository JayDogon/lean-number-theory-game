import GameApi

/-! Tactic cards: Logic and Witnesses categories. Each card: what it does, the insertion
template, and one example different from the level that introduces it. -/

/--
`rfl` closes a goal of the form `a = a`, or `a = b` when the two sides are *the same by
definition* (Lean unfolds definitions and computes). It does not search for a proof.

**Example.** The goal `2 + 2 = 4` is closed by `rfl`, because `2 + 2` computes to `4`.
The goal `a + b = b + a` is **not**: the two sides are equal, but not by computation.
-/
TacticDoc rfl in "Logic" insert "rfl"

/--
`exact e` closes the goal with the term `e`, whose type must be exactly the goal.
A hypothesis `h : P` is a term of type `P`, so `exact h` closes the goal `P`.

**Example.** With `k : 3 ≤ n` in the context and goal `3 ≤ n`, type `exact k`.
If you name a hypothesis that does not exist, Lean answers `unknown identifier`;
read the context, fix the name, and submit again.
-/
TacticDoc exact in "Logic" insert "exact $+"

/--
`intro h` proves an implication `P → Q` (or a `∀`) by assuming its left side: `h : P` is
added to the context and the goal becomes `Q`. Pick any name in place of `h`.

**Example.** Goal `x = 2 → x + 1 = 3`. After `intro hx`, the context has `hx : x = 2` and
the goal is `x + 1 = 3`.
-/
TacticDoc intro in "Logic" insert "intro $+"

/--
`apply f` uses an implication `f : P → Q` backwards: if the goal is `Q`, the goal becomes `P`.
If `f` has several hypotheses, one new goal appears for each.

**Example.** With `f : x ≤ 3 → x < 10` and goal `x < 10`, `apply f` leaves the goal `x ≤ 3`.
The forward form `exact f hx` closes it directly when `hx : x ≤ 3` is in the context.
-/
TacticDoc apply in "Logic" insert "apply $+"

/--
`rw [h]` rewrites the goal with the equation `h : x = y`, replacing `x` by `y` everywhere.
`rw [← h]` replaces `y` by `x`. Several equations can be listed: `rw [h, k]`. Afterwards
`rw` tries `rfl`, so goals of the form `t = t` close on their own. Use `rw [h] at k` to
rewrite inside the hypothesis `k` instead of the goal.

**Example.** With `h : m = 2 * n` and goal `m + m = 4 * n`, `rw [h]` gives the goal
`2 * n + 2 * n = 4 * n`.
-/
TacticDoc rw in "Logic" insert "rw [$+]"

/--
`use t` proves a goal `∃ x, P x` by supplying the witness `t`; the goal becomes `P t`, and
`use` closes it on its own when a hypothesis already states it.

**Example.** Goal `∃ m, m + 2 = 5`: `use 3` leaves `3 + 2 = 5`, which `use` closes by
computation.
-/
TacticDoc use in "Witnesses" insert "use $+"

/--
`refine ⟨t, ?_⟩` supplies the witness of an existential goal and leaves the remaining part
as a new goal. Each `?_` is a hole that becomes a goal; a proof with an open hole is not
finished.

**Example.** Goal `∃ m, 2 ≤ m ∧ m ≤ 4`: `refine ⟨3, ?_, ?_⟩` leaves the goals `2 ≤ 3` and
`3 ≤ 4`.
-/
TacticDoc refine in "Witnesses" insert "refine ⟨$+, ?_⟩"

/--
`obtain ⟨x, hx⟩ := h` takes a hypothesis `h : ∃ t, P t` apart into a witness `x` and a proof
`hx : P x`. The same pattern splits an `∧`: `obtain ⟨h₁, h₂⟩ := h`. Choose any names.

**Example.** From `h : ∃ m, n = 2 * m`, `obtain ⟨m, hm⟩ := h` gives `m : ℕ` and
`hm : n = 2 * m`.
-/
TacticDoc obtain in "Witnesses" insert "obtain ⟨$+, $+⟩ := $+"

/--
`rcases h with ⟨x, hx⟩` does the same as `obtain ⟨x, hx⟩ := h`: it destructures `h`. Its
patterns also split an `∨` into two goals: `rcases h with h₁ | h₂`.

**Example.** From `h : ∃ m, n = 2 * m`, `rcases h with ⟨m, hm⟩` gives `m` and
`hm : n = 2 * m`.
-/
TacticDoc rcases in "Witnesses" insert "rcases $+ with ⟨$+, $+⟩"

/--
`calc` writes a chain of equalities (or inequalities), one step per line, each with its own
justification after `:=`. `_` stands for the previous right-hand side.

    calc a = b := h₁
      _ = c := by rw [h₂]
      _ = d := Nat.mul_comm c₁ c₂

The whole block proves `a = d`. Continuation lines are indented more than `calc`.

**Example.** With `h : x = 2`, `calc x + x = 2 + 2 := by rw [h]
  _ = 4 := rfl` proves `x + x = 4`.
-/
TacticDoc «calc» in "Logic" insert "calc $+ = $+ := $+\n  _ = $+ := $+"

/--
`have name : statement := proof` adds a new hypothesis to the context after proving it. The
proof can be a term, a `calc` block, or `by` followed by moves.

**Example.** `have h2 : 0 < 2 := by omega` adds `h2 : 0 < 2`; `have hk := f h` adds `hk`
with the type of `f h`.
-/
TacticDoc «have» in "Logic" insert "have $+ : $+ := $+"
