import GameApi
import Game.Lib.BoundTools

/-! World-local cards for W4 (`Escape`). -/

/--
**Factorial.** `Nat.factorial n` (displayed `n.factorial`) is `1 * 2 * ⋯ * n`, with
`Nat.factorial 0 = 1`. It is defined by recursion: `Nat.factorial (n + 1) = (n + 1) * Nat.factorial n`.

**Example.** `Nat.factorial 4 = 24`.
-/
DefinitionDoc Nat.factorial as "Nat.factorial" in "Divisibility"

/--
**Library.** `Nat.factorial_succ n : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n`: the
recursion step of the factorial. Use it with `rw` in the successor case of an induction.

**Example.** `rw [Nat.factorial_succ]` turns the goal `d ∣ Nat.factorial (n + 1)` into
`d ∣ (n + 1) * Nat.factorial n`.
-/
TheoremDoc Nat.factorial_succ as "Nat.factorial_succ" in "Library"

/--
**Library.** `Nat.factorial_pos n : 0 < Nat.factorial n`: every factorial is positive
(`Nat.factorial 0 = 1`).

**Example.** From `Nat.factorial_pos 5` and `omega`, `1 < Nat.factorial 5 + 1`.
-/
TheoremDoc Nat.factorial_pos as "Nat.factorial_pos" in "Library"

/--
**Sets of naturals.** `{x : ℕ | P x}` is the set of all `x` with property `P`, and
`a ∈ {x : ℕ | P x}` *means* `P a` (so `exact h` with `h : P a` proves the membership).
`Set.Finite S` says `S` has finitely many elements; `Set.Infinite S` is defined as
`¬ Set.Finite S`, so a proof of `Set.Infinite S` starts with `intro hfin`.

**Example.** `3 ∈ {x : ℕ | x.Prime}` is the statement `Nat.Prime 3`.
-/
DefinitionDoc Set.Infinite as "Set.Infinite" in "Finite counting"

/--
**Library.** `NTGame.finite_bounded S (h : S.Finite) : ∃ N, ∀ x ∈ S, x ≤ N`: a finite set
of natural numbers has an upper bound.

**Example.** `obtain ⟨N, hN⟩ := finite_bounded S hfin` gives `hN : ∀ x ∈ S, x ≤ N`; then
`hN 7 h7` is `7 ≤ N` whenever `h7 : 7 ∈ S`.
-/
TheoremDoc NTGame.finite_bounded as "finite_bounded" in "Library"
