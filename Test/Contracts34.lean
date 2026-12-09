import Game.Levels.Euclid
import Game.Levels.Escape
import Game.Rewards.Euclid
import Game.Rewards.Escape

/-! Gate 2: exported types of the World 3 and World 4 statements and rewards (design ledger). -/

namespace NTGame.Contracts

-- World 3 · Euclid's engine
example : ∀ (d a b : ℕ), d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b := NTGame.gcdTest
example : ∀ (q r a b g u v : ℤ), b = q * a + r → g = u * r + v * a → g = (v - u * q) * a + u * b := NTGame.liftBezoutStep
example : ∀ (a b : ℕ), ∃ s t : ℤ, (Nat.gcd a b : ℤ) = s * (a : ℤ) + t * (b : ℤ) := NTGame.bezout
example : ∀ (a b c : ℕ), a.Coprime b → a ∣ b * c → a ∣ c := NTGame.cancelCoprime
example : ∀ (p a : ℕ), p.Prime → ¬ p ∣ a → p.Coprime a := NTGame.primeOrCoprime
example : ∀ (n : ℕ), 1 < n → ∃ p : ℕ, p.Prime ∧ p ∣ n := NTGame.primeFactor
example : ∀ (p a b : ℕ), p.Prime → p ∣ a * b → p ∣ a ∨ p ∣ b := NTGame.euclidProduct
example : ∀ (p a : ℕ), p.Prime → p ∣ a * a → p ∣ a := NTGame.euclidSquare
example : ∀ (p a : ℕ), p.Prime → p ∣ a ^ 2 → p ∣ a := NTGame.euclidSq
example : ∀ (a b : ℕ), a.Coprime b ↔ ¬ ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ q ∣ b := NTGame.coprime_iff_no_common_prime

-- World 4 · Escape every bound
example : ∀ (d n : ℕ), 0 < d → d ≤ n → d ∣ Nat.factorial n := NTGame.inFactorial
example : ∀ (p t v : ℕ), p.Prime → p ∣ t → p ∣ v → v ≠ t + 1 ∧ v + 1 ≠ t := NTGame.avoidOne
example : ∀ (n p : ℕ), p.Prime → p ∣ Nat.factorial n + 1 → n < p := NTGame.factorialEscape
example : ∀ (n : ℕ), ∃ p : ℕ, n < p ∧ p.Prime := NTGame.largerPrime
example : Set.Infinite {p : ℕ | p.Prime} := NTGame.infinitelyMany
example : ∀ (S : Set ℕ), (∀ N : ℕ, ∃ x ∈ S, N < x) → S.Infinite := NTGame.infinite_of_unbounded

-- edge cases named in the ledger
example : Nat.gcd 0 0 = 0 := rfl
example : ∃ s t : ℤ, (Nat.gcd 0 0 : ℤ) = s * 0 + t * 0 := NTGame.bezout 0 0
example : ¬ ((6 : ℕ) ∣ 2 ∨ (6 : ℕ) ∣ 3) := by decide            -- Euclid's lemma fails for 6
example : (6 : ℕ) ∣ 2 * 3 := ⟨1, rfl⟩
example : Nat.factorial 5 + 1 = 11 ^ 2 := rfl                    -- n! + 1 need not be prime
example : (0 : ℕ) < Nat.factorial 0 := Nat.factorial_pos 0
example : ∃ p : ℕ, 0 < p ∧ p.Prime := NTGame.largerPrime 0
example : ∃ p : ℕ, 1 < p ∧ p.Prime := NTGame.largerPrime 1
example (p : ℕ) (hp : p.Prime) : (p ∣ 0 → p ∣ 0 → (0 : ℕ) ≠ 0 + 1 ∧ 0 + 1 ≠ 0) := NTGame.avoidOne p 0 0 hp

end NTGame.Contracts
