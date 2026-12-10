import GameApi
import Mathlib.Data.Nat.Notation

/-! Definition cards. A card gives the definition itself, in words and in Lean, and one
example that is *different* from the level that introduces it. -/

/--
**Divisibility.** For natural numbers (and for integers), `a ∣ b` is *defined* as

    ∃ t, b = a * t

so a proof of `a ∣ b` is a pair ⟨witness, certificate⟩, and a hypothesis `h : a ∣ b` can be
taken apart into such a pair. It is not division: `0 ∣ 0` holds (witness `0`), `0 ∣ 1`
does not, and `7 ∣ 0` holds with witness `0`.

**Example.** `3 ∣ 12` is proved by `⟨4, rfl⟩`, since `12 = 3 * 4` by computation.
-/
DefinitionDoc Dvd as "∣" in "Divisibility"
