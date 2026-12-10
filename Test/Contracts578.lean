import Game.Levels.Clock
import Game.Levels.Triples
import Game.Levels.Lattice
import Game.Rewards.Triples

/-! Gate 2: exported types of the Clock (W5) and Lattice (W8) statements against the ledger
(the Triples lane ships its own Test/TriplesContracts.lean). -/

namespace NTGame.Contracts

-- World 5 · The modular clock
example : ∀ (a b : ℤ) (m : ℕ), (a : ZMod m) = (b : ZMod m) ↔ (m : ℤ) ∣ b - a := NTGame.sameClock
example : ∀ (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ), (∏ v : (ZMod p)ˣ, u * v) = ∏ v : (ZMod p)ˣ, v := NTGame.moveUnits
example : ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), a ≠ 0 → a ^ (p - 1) = 1 := NTGame.fermat
example : ∀ (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) (k : ℕ), u ^ k = 1 → orderOf u ∣ k := NTGame.orderDivides
example : ∀ (p : ℕ) [Fact p.Prime] (z : ZMod p), z ^ 2 = 1 → z = 1 ∨ z = -1 := NTGame.onlySigns
example : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → NTGame.Root 1 p → p % 4 = 1 := NTGame.minusOneForcesFour
example : ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 0 < e → e ∣ p - 1 → ∃ u : (ZMod p)ˣ, orderOf u = e := NTGame.subperiod
example : ∀ (p : ℕ), p.Prime → (NTGame.Root 1 p ↔ p = 2 ∨ p % 4 = 1) := NTGame.minusOneClock
example : ∀ (d : ℤ) (p : ℕ), NTGame.Root d p = ∃ r : ZMod p, r ^ 2 = -(d : ZMod p) := fun _ _ => rfl

-- World 8 · One collision, two squares
example : ∀ (p : ℕ), p.Prime → (Nat.sqrt p) ^ 2 < p ∧ p < (Nat.sqrt p + 1) ^ 2 := NTGame.primeBetweenSquares
example : ∀ (p : ℕ) [Fact p.Prime] (r : ZMod p), ∃ U V : NTGame.Box (Nat.sqrt p), U ≠ V ∧ NTGame.key p r U = NTGame.key p r V := NTGame.boxCollision
example : ∀ (p : ℕ) [Fact p.Prime] (r : ZMod p), ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ (Nat.sqrt p : ℤ) ∧ |b| ≤ (Nat.sqrt p : ℤ) ∧ (a : ZMod p) = r * (b : ZMod p) := NTGame.shortVector
example : ∀ (d a b : ℤ) (p : ℕ) (r : ZMod p), r ^ 2 = -(d : ZMod p) → (a : ZMod p) = r * (b : ZMod p) → (p : ℤ) ∣ NTGame.Q d a b := NTGame.rootDividesNorm
example : ∀ (p : ℕ), p.Prime → ∀ (d : ℤ), 0 < d → NTGame.Root d p → ∃ a b m : ℤ, 0 < m ∧ m < d + 1 ∧ NTGame.Q d a b = (p : ℤ) * m := NTGame.smallMultiple
example : ∀ (p : ℕ), p.Prime → NTGame.Root 1 p → NTGame.Rep 1 p := NTGame.twoSquaresFromRoot
example : ∀ (p : ℕ), p.Prime → (NTGame.Rep 1 p ↔ p = 2 ∨ p % 4 = 1) := NTGame.twoSquaresPrime
example : ∀ (d a b : ℤ), NTGame.Q d a b = a ^ 2 + d * b ^ 2 := fun _ _ _ => rfl
example : ∀ (d : ℤ) (p : ℕ), NTGame.Rep d p = ∃ a b : ℤ, NTGame.Q d a b = (p : ℤ) := fun _ _ => rfl

-- ledger edge cases
example : (2 : ℕ) % 4 ≠ 1 ∧ ((2 : ℕ) = 2 ∨ (2 : ℕ) % 4 = 1) := ⟨by decide, Or.inl rfl⟩   -- `hp2` matters at 2
example : Nat.sqrt 2 = 1 ∧ (1 : ℕ) ^ 2 < 2 ∧ 2 < (1 + 1) ^ 2 :=
  ⟨(Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm, by decide, by decide⟩   -- Nat.sqrt is well-founded: no rfl

end NTGame.Contracts
