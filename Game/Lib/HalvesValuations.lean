import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # `NTGame.Lib.HalvesValuations`: exact halves, prime valuations, and triple definitions.

Support module for World 7 (`Triples`). Provides:
* World-local definitions `T`, `Params`, `Legs` for positive primitive Pythagorean triples.
* Exact halves mechanics for odd `x < z` with `z` odd (`halves`).
* Three small prime-valuation facts (`factorization_mul_eq_sq`, `factorization_coprime`,
  `sq_of_even_factorization`) exposed separately — **not** a proof of `splitHalves` or
  `splitSquare`.
* Order/injectivity of squaring on `ℕ` and tiny structural helpers.
-/

namespace NTGame

/-- A primitive Pythagorean triple `(x, y, z)` of naturals: `x^2 + y^2 = z^2` and `gcd x y = 1`. -/
def T (x y z : ℕ) : Prop := x ^ 2 + y ^ 2 = z ^ 2 ∧ x.Coprime y

/-- Euclid parameters `(m, k)` for a primitive Pythagorean triple:
`0 < k < m`, `m.Coprime k`, and `m, k` of opposite parity. -/
def Params (m k : ℕ) : Prop := 0 < k ∧ k < m ∧ m.Coprime k ∧ m % 2 ≠ k % 2

/-- The legs `(x, y)` match `(m^2 - k^2, 2*m*k)` in either order. -/
def Legs (x y m k : ℕ) : Prop :=
  (x = m ^ 2 - k ^ 2 ∧ y = 2 * m * k) ∨ (y = m ^ 2 - k ^ 2 ∧ x = 2 * m * k)

/-- Exact halves: for odd `x < z` with `z` odd, `A = (z + x) / 2` and `B = (z - x) / 2` satisfy
the six linear identities and bounds. -/
theorem halves (x z : ℕ) (hx : x % 2 = 1) (hz : z % 2 = 1) (hlt : x < z) :
    0 < (z - x) / 2 ∧ (z - x) / 2 < (z + x) / 2 ∧
      z = (z + x) / 2 + (z - x) / 2 ∧ x = (z + x) / 2 - (z - x) / 2 ∧
      2 * ((z + x) / 2) = z + x ∧ 2 * ((z - x) / 2) = z - x := by
  omega

/-- For positive naturals with `A * B = c ^ 2`, every prime valuation of `A` plus that of `B`
is twice that of `c`. -/
theorem factorization_mul_eq_sq (A B c : ℕ) (hA : 0 < A) (hB : 0 < B)
    (e : A * B = c ^ 2) (ℓ : ℕ) :
    A.factorization ℓ + B.factorization ℓ = 2 * c.factorization ℓ := by
  have h1 : (A * B).factorization ℓ = (c ^ 2).factorization ℓ := by rw [e]
  rw [Nat.factorization_mul hA.ne' hB.ne', Nat.factorization_pow] at h1
  simpa using h1

/-- Coprime naturals share no prime factor: for every `ℓ`, at least one valuation is zero. -/
theorem factorization_coprime (A B : ℕ) (h : A.Coprime B) (ℓ : ℕ) :
    A.factorization ℓ = 0 ∨ B.factorization ℓ = 0 := by
  by_contra hc
  have hA : A.factorization ℓ ≠ 0 := fun h0 => hc (Or.inl h0)
  have hB : B.factorization ℓ ≠ 0 := fun h0 => hc (Or.inr h0)
  have h1 : ℓ ∣ A := Nat.dvd_of_factorization_pos hA
  have h2 : ℓ ∣ B := Nat.dvd_of_factorization_pos hB
  have hℓ : ℓ.Prime := by
    by_contra hnp
    exact hA ((Nat.factorization_eq_zero_iff A ℓ).2 (Or.inl hnp))
  have hg : ℓ ∣ Nat.gcd A B := Nat.dvd_gcd h1 h2
  rw [h] at hg
  exact hℓ.one_lt.ne' (Nat.dvd_one.1 hg)

/-- A positive natural number whose prime valuations are all even is a square. -/
theorem sq_of_even_factorization (n : ℕ) (hn : 0 < n)
    (h : ∀ ℓ, n.factorization ℓ % 2 = 0) : ∃ k, n = k ^ 2 := by
  refine ⟨∏ ℓ ∈ n.factorization.support, ℓ ^ (n.factorization ℓ / 2), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  unfold Finsupp.prod
  apply Finset.prod_congr rfl
  intro ℓ _
  have hm := h ℓ
  rw [← pow_mul]
  congr 1
  omega

/-- Strict monotonicity of squaring on `ℕ` in reverse: `a ^ 2 < b ^ 2 → a < b`. -/
theorem lt_of_sq_lt_sq (a b : ℕ) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

/-- Monotonicity of squaring on `ℕ`: `a ≤ b → a ^ 2 ≤ b ^ 2`. -/
theorem sq_le_sq_of_le (a b : ℕ) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

/-- Injectivity of squaring on `ℕ`: `a ^ 2 = b ^ 2 → a = b`. -/
theorem eq_of_sq_eq_sq (a b : ℕ) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

/-- Positivity from a positive square on `ℕ`: `0 < a ^ 2 → 0 < a`. -/
theorem pos_of_sq_pos (a : ℕ) (h : 0 < a ^ 2) : 0 < a := by
  nlinarith

/-- Symmetry of coprimality: `a.Coprime b → b.Coprime a`. -/
theorem coprime_symm (a b : ℕ) (h : a.Coprime b) : b.Coprime a :=
  Nat.Coprime.symm h

/-- If `0 < b`, then `0 < Nat.gcd a b`. -/
theorem gcd_pos_of_pos_right (a b : ℕ) (hb : 0 < b) : 0 < Nat.gcd a b :=
  Nat.gcd_pos_of_pos_right a hb

/-- Every prime is at least `2`. -/
theorem prime_two_le (p : ℕ) (hp : p.Prime) : 2 ≤ p :=
  hp.two_le

end NTGame
