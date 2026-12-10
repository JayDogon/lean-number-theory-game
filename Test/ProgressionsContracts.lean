import Game.Levels.Progressions
import Game.Rewards.Progressions

/-! Gate 2: exported types of the World 6 (`Progressions`) statements, helpers and rewards
(design ledger), plus concrete edge cases. AI-assisted (T160 Stage 2). -/

namespace NTGame.Contracts

-- World 6 · Primes with a return address: exported statement types
example : ∀ (q c : ℕ), NTGame.UnboundedClass q c = ∀ n : ℕ, ∃ p : ℕ, n < p ∧ p.Prime ∧ p % q = c :=
  fun _ _ => rfl
example : ∀ (q a b : ℕ), q = 4 ∨ q = 6 → (a * b) % q = q - 1 → a % q = q - 1 ∨ b % q = q - 1 :=
  NTGame.minusProduct
example : ∀ (q N : ℕ), q = 4 ∨ q = 6 → N % q = q - 1 → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % q = q - 1 :=
  NTGame.minusFactor
example : ∀ (q n p : ℕ), q = 4 ∨ q = 6 → p.Prime → p ∣ q * Nat.factorial n - 1 → n < p :=
  NTGame.newMinusFactor
example : NTGame.UnboundedClass 4 3 := NTGame.threeFour
example : NTGame.UnboundedClass 6 5 := NTGame.fiveSix
example : NTGame.UnboundedClass 4 1 := NTGame.oneFour

-- helpers (Game/Lib/ProgressionsTools.lean)
example : ∀ (x : ℕ), x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := NTGame.mod_four_cases
example : ∀ (x : ℕ), x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 :=
  NTGame.mod_six_cases

-- rewards (Game/Rewards/Progressions.lean)
example : ∀ (q c : ℕ), NTGame.UnboundedClass q c → Set.Infinite {p : ℕ | p.Prime ∧ p % q = c} :=
  NTGame.unboundedClass_infinite
example : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3} := NTGame.infinitelyMany_threeFour
example : Set.Infinite {p : ℕ | p.Prime ∧ p % 6 = 5} := NTGame.infinitelyMany_fiveSix
example : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 1} := NTGame.infinitelyMany_oneFour

-- Edge cases. 35 = 5 * 7 ≡ 3 (mod 4): the factor in class 3 is 7, not 5.
example : 5 % 4 = 3 ∨ 7 % 4 = 3 := NTGame.minusProduct 4 5 7 (Or.inl rfl) (by decide)
example : ¬ (5 % 4 = 3) := by decide
example : ∃ p : ℕ, p.Prime ∧ p ∣ 35 ∧ p % 4 = 3 := NTGame.minusFactor 4 35 (Or.inl rfl) (by decide)
example : ∃ p : ℕ, p.Prime ∧ p ∣ 35 ∧ p % 6 = 5 := NTGame.minusFactor 6 35 (Or.inr rfl) (by decide)
-- n = 0 and n = 1: 4·0! − 1 = 3 = 4·1! − 1, and 3 is a new prime beyond 0 and 1.
example : 0 < 3 := NTGame.newMinusFactor 4 0 3 (Or.inl rfl) Nat.prime_three (by decide)
example : 1 < 3 := NTGame.newMinusFactor 4 1 3 (Or.inl rfl) Nat.prime_three (by decide)
-- n = 2: 4·2! − 1 = 7.
example : 2 < 7 := NTGame.newMinusFactor 4 2 7 (Or.inl rfl) Nat.prime_seven (by decide)
-- q = 6, n = 3: 6·3! − 1 = 35 = 5·7, both prime factors lie in class 5 mod 6 and exceed 3.
example : 3 < 5 := NTGame.newMinusFactor 6 3 5 (Or.inr rfl) Nat.prime_five (by decide)
example : 3 < 7 := NTGame.newMinusFactor 6 3 7 (Or.inr rfl) Nat.prime_seven (by decide)
-- the classes are non-vacuous: each theorem yields a prime above 100
example : ∃ p : ℕ, 100 < p ∧ p.Prime ∧ p % 4 = 3 := NTGame.threeFour 100
example : ∃ p : ℕ, 100 < p ∧ p.Prime ∧ p % 6 = 5 := NTGame.fiveSix 100
example : ∃ p : ℕ, 100 < p ∧ p.Prime ∧ p % 4 = 1 := NTGame.oneFour 100
-- and a class with no primes at all is not unbounded (4 ∣ p contradicts primality)
example : ¬ NTGame.UnboundedClass 4 0 := by
  intro h
  obtain ⟨p, hp4, hpr, hm⟩ := h 4
  have h4 : 4 ∣ p := Nat.dvd_of_mod_eq_zero hm
  rcases Nat.Prime.eq_one_or_self_of_dvd hpr 4 h4 with h | h <;> omega

end NTGame.Contracts
