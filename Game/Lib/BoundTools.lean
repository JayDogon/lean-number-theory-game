import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Factorial.Basic

/-! # `NTGame.Lib.BoundTools`: a finite set of naturals is bounded.

Support card for World 4 (kept separate from the Clock lane's `FiniteTools`). -/

namespace NTGame

/-- A finite set of natural numbers has an upper bound. -/
theorem finite_bounded (S : Set ℕ) (h : S.Finite) : ∃ N : ℕ, ∀ x ∈ S, x ≤ N := by
  obtain ⟨N, hN⟩ := h.bddAbove
  exact ⟨N, fun x hx => hN hx⟩

end NTGame
