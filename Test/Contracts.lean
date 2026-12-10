import Game.Levels.FirstSteps
import Game.Levels.Divisors

/-! Gate 2: the exported *types* of the level statements, checked against the design ledger.
Each `example` is a type ascription of the statement constant; a drifted signature fails to
elaborate. Worlds are appended here as they land. -/

namespace NTGame.Contracts

-- World 1 · First steps
example : ∀ (n : ℕ), n = n := NTGame.firstReflection
example : ∀ (a b : ℕ), a = b → a = b := NTGame.readContext
example : ∀ (P : Prop), P → P := NTGame.openArrow
example : ∀ (P R : Prop), (P → R) → P → R := NTGame.workBackward
example : ∀ (a b c : ℕ), a = b → b = c → a = c := NTGame.changeLabel
example : ∀ (a b k : ℕ), b = a * k → a ∣ b := NTGame.packDivisor

-- World 2 · The divisor workshop
example : ∀ (a b : ℕ), a ∣ b → ∃ t, b = t * a := NTGame.unpackDivisor
example : ∀ (a b c : ℕ), a ∣ b → b ∣ c → a ∣ c := NTGame.chainDivisor
example : ∀ (a b : ℕ), (a ≤ b → a - b = 0) ∧ (((a : ℤ) - (b : ℤ)) + b = a) := NTGame.twoSubtractions
example : ∀ (u : ℕ), u ∣ 1 ↔ u = 1 := NTGame.natUnit
example : ∀ (u : ℤ), u ∣ 1 ↔ u = 1 ∨ u = -1 := NTGame.intUnits
example : ∀ (a b : ℕ), 0 < b → a ∣ b → a ≤ b := NTGame.boundDivisor
example : ∀ (d a b s t : ℤ), d ∣ a → d ∣ b → d ∣ s * a + t * b := NTGame.linearCombo

-- edge cases of the divisibility definition the levels rely on
example : (0 : ℕ) ∣ 0 := NTGame.packDivisor 0 0 0 rfl
example : (7 : ℕ) ∣ 0 := NTGame.packDivisor 7 0 0 rfl
example : ¬ ((0 : ℕ) ∣ 1) := by decide
example : ((2 - 5 : ℕ) : ℤ) = 0 := rfl
example : (2 : ℤ) - 5 = -3 := rfl
example : (2 - 5 : ℕ) = 0 := (NTGame.twoSubtractions 2 5).1 (by decide)
example (d a b : ℤ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  have h := NTGame.linearCombo d a b 1 (-1) ha hb
  have e : 1 * a + (-1) * b = a - b := by ring
  rw [e] at h
  exact h
-- `boundDivisor` really needs positivity: `7 ∣ 0` holds but `7 ≤ 0` does not
example : (7 : ℕ) ∣ 0 ∧ ¬ (7 : ℕ) ≤ 0 := ⟨NTGame.packDivisor 7 0 0 rfl, by decide⟩

end NTGame.Contracts
