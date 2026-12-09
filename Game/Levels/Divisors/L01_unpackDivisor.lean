import Game.Levels.FirstSteps
import Mathlib.Tactic.Use

World "Divisors"
Level 1
Title "Take a divisibility apart"

Introduction "
In the last world you *built* a proof of `a ∣ b` from a witness and a certificate. Now a
hypothesis `h : a ∣ b` is **given**, and you need its witness. Since `a ∣ b` means
`∃ t, b = a * t`, the hypothesis contains a number `t` and an equation `b = a * t`. The
move that takes them out is

    obtain ⟨t, ht⟩ := h

which adds `t : ℕ` and `ht : b = a * t` to the context. (The names are yours to choose;
`rcases h with ⟨t, ht⟩` does exactly the same.)

The goal asks for `∃ t, b = t * a`, the factors in the other order. Supply the witness
with `use t`; the remaining goal is `b = t * a`, which differs from `ht` by the order of a
product. The library fact `Nat.mul_comm a t : a * t = t * a` fixes that: rewrite the goal
(or `ht`) with it. No division is involved anywhere: the witness is *read off*, not
computed.
"

/-- From `a ∣ b`, produce `t` with `b = t * a`. -/
TheoremDoc NTGame.unpackDivisor as "unpackDivisor" in "Proved here"

namespace NTGame

/-- From `a ∣ b` obtain `t` with `b = t * a`. -/
Statement unpackDivisor (a b : ℕ) (h : a ∣ b) : ∃ t, b = t * a := by
  Hint "Take the hypothesis apart first: `obtain ⟨t, ht⟩ := {h}`."
  obtain ⟨t, ht⟩ := h
  Hint "`{t}` is the witness. Type `use {t}`."
  use t
  Hint "The goal is `{b} = {t} * {a}` and `{ht} : {b} = {a} * {t}`. Rewrite the goal with
  `Nat.mul_comm`: `rw [Nat.mul_comm]` turns the right-hand side around; then `{ht}` matches."
  Hint (hidden := true) "`rw [Nat.mul_comm]` then `exact {ht}`. Or rewrite inside the
  hypothesis: `rw [Nat.mul_comm] at {ht}` and `exact {ht}`."
  Branch
    rw [Nat.mul_comm] at ht
    exact ht
  Branch
    rw [ht, Nat.mul_comm]
  rw [Nat.mul_comm]
  exact ht

end NTGame


Conclusion "
`obtain ⟨t, ht⟩ := h` is the inverse of `exact ⟨k, h⟩`: the same angle brackets, now as a
*pattern* that names the two parts of an existing proof.

`Nat.mul_comm` is your first **library** card. It is a theorem someone else proved; the
card shows its statement, and `rw` can use it like any equation. Library cards are
labelled *Library* in the inventory; the ones labelled *Proved here* are yours.
"

NewTactic obtain rcases
NewTheorem Nat.mul_comm
