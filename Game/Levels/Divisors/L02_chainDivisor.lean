import Game.Levels.Divisors.L01_unpackDivisor

World "Divisors"
Level 2
Title "Chain two divisibilities"

Introduction "
If `a ∣ b` and `b ∣ c` then `a ∣ c`. Both hypotheses are packed; unpack both. From
`b = a * t` and `c = b * u` you get `c = a * (t * u)`, so the witness for `a ∣ c` is the
product `t * u`.

This is the first proof with a real *computation* inside, and the first that needs more
than one line at a time. Two pieces of editing to know:

* **Enter** sends the move. **Shift+Enter** inserts a new line without sending, for moves
  that span several lines.
* Lean reads indentation. A multi-line move keeps its continuation lines indented more
  than its first line.

A `calc` block chains equalities and is the standard way to write such a computation:

    calc c = b * u := hu
      _ = (a * t) * u := by rw [ht]
      _ = a * (t * u) := Nat.mul_assoc a t u

Each line states one step; after `:=` comes its justification: a hypothesis, `by` followed
by moves, or a library card. `_` stands for *the previous right-hand side*. Give the
whole chain a name with `have hc : c = a * (t * u) := calc …` and then finish with
`exact ⟨t * u, hc⟩`.

If you prefer, open **Raw** mode (the toggle above the input) to see and edit the whole
proof as one text; switching back keeps your steps.
"

/-- If `a ∣ b` and `b ∣ c` then `a ∣ c`. -/
TheoremDoc NTGame.chainDivisor as "chainDivisor" in "Proved here"

namespace NTGame

/-- Divisibility is transitive. -/
Statement chainDivisor (a b c : ℕ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  Hint "Unpack both hypotheses: `obtain ⟨t, ht⟩ := {hab}` and `obtain ⟨u, hu⟩ := {hbc}`."
  obtain ⟨t, ht⟩ := hab
  Hint "Now the second one: `obtain ⟨u, hu⟩ := {hbc}`."
  obtain ⟨u, hu⟩ := hbc
  Hint "You have `{ht} : {b} = {a} * {t}` and `{hu} : {c} = {b} * {u}`. The witness for `{a} ∣ {c}`
  is `{t} * {u}`. Prove `{c} = {a} * ({t} * {u})` with a `calc` block (or by rewriting
  `{hu}` with `{ht}` and `Nat.mul_assoc`), then hand over the pair."
  Hint (hidden := true) "
  have hc : {c} = {a} * ({t} * {u}) := calc
    {c} = {b} * {u} := {hu}
    _ = ({a} * {t}) * {u} := by rw [{ht}]
    _ = {a} * ({t} * {u}) := Nat.mul_assoc {a} {t} {u}
  exact ⟨{t} * {u}, hc⟩"
  Branch
    rw [hu, ht, Nat.mul_assoc]
    exact ⟨t * u, rfl⟩
  Branch
    use t * u
    rw [hu, ht, Nat.mul_assoc]
  have hc : c = a * (t * u) := calc
    c = b * u := hu
    _ = (a * t) * u := by rw [ht]
    _ = a * (t * u) := Nat.mul_assoc a t u
  exact ⟨t * u, hc⟩

end NTGame


Conclusion "
`calc` made the computation legible: one equality per line, one reason per line. `have`
gave the result a name so the final `exact` could use it.

This theorem, `chainDivisor`, is now a card. Euclid's world and the escape world will use
it directly: a prime factor of a divisor is a prime factor of the number.
"

NewTactic «calc» «have»
NewTheorem Nat.mul_assoc
