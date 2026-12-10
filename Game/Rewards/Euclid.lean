import Game.Levels.Euclid

/-! # Rewards of World 3: corollaries of Euclid's lemma.

Ordinary proved theorems built only from earned level statements and library cards; later
worlds receive them as cards. -/

namespace NTGame

/-- A prime dividing a square `a * a` divides `a`. -/
theorem euclidSquare (p a : ℕ) (hp : p.Prime) (h : p ∣ a * a) : p ∣ a := by
  rcases euclidProduct p a a hp h with h1 | h2
  · exact h1
  · exact h2

/-- A prime dividing `a ^ 2` divides `a`. -/
theorem euclidSq (p a : ℕ) (hp : p.Prime) (h : p ∣ a ^ 2) : p ∣ a := by
  rw [pow_two] at h
  exact euclidSquare p a hp h

/-- The gcd of two numbers is `0` only when both are. -/
theorem gcd_eq_zero_both (a b : ℕ) (h : Nat.gcd a b = 0) : a = 0 ∧ b = 0 :=
  Nat.gcd_eq_zero_iff.mp h

/-- Post-W3 card: coprime means no common prime factor. -/
theorem coprime_iff_no_common_prime (a b : ℕ) :
    a.Coprime b ↔ ¬ ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ q ∣ b := by
  constructor
  · intro h ⟨q, hq, hqa, hqb⟩
    have hg : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
    have h1 : Nat.gcd a b = 1 := h
    rw [h1] at hg
    have hq1 : q = 1 := (natUnit q).mp hg
    exact absurd hq1 hq.one_lt.ne'
  · intro h
    by_cases hg : Nat.gcd a b = 1
    · exact hg
    · exfalso
      apply h
      by_cases h0 : Nat.gcd a b = 0
      · obtain ⟨ha, hb⟩ := gcd_eq_zero_both a b h0
        exact ⟨2, Nat.prime_two, by rw [ha]; exact ⟨0, rfl⟩, by rw [hb]; exact ⟨0, rfl⟩⟩
      · obtain ⟨q, hq, hqg⟩ := primeFactor (Nat.gcd a b) (by omega)
        exact ⟨q, hq, chainDivisor q (Nat.gcd a b) a hqg (Nat.gcd_dvd_left a b),
          chainDivisor q (Nat.gcd a b) b hqg (Nat.gcd_dvd_right a b)⟩

end NTGame
