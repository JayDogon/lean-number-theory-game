import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Spike W7: exact halves, valuations, the square reconstruction. -/

namespace NTGameSpike

/-- Exact halves: for odd `x < z` with `z` odd, `A = (z+x)/2` and `B = (z-x)/2` satisfy the
four linear identities. -/
theorem halves (x z : ℕ) (hx : x % 2 = 1) (hz : z % 2 = 1) (hlt : x < z) :
    0 < (z - x) / 2 ∧ (z - x) / 2 < (z + x) / 2 ∧ z = (z + x) / 2 + (z - x) / 2 ∧
      x = (z + x) / 2 - (z - x) / 2 ∧ 2 * ((z + x) / 2) = z + x ∧ 2 * ((z - x) / 2) = z - x := by
  omega

/-- For positive naturals with `A*B = c^2`, every prime valuation of `A` plus that of `B`
is twice that of `c`. -/
theorem factorization_mul_eq_sq (A B c : ℕ) (hA : 0 < A) (hB : 0 < B) (e : A * B = c^2) (ℓ : ℕ) :
    A.factorization ℓ + B.factorization ℓ = 2 * c.factorization ℓ := by
  have h1 : (A * B).factorization ℓ = (c ^ 2).factorization ℓ := by rw [e]
  rw [Nat.factorization_mul hA.ne' hB.ne', Nat.factorization_pow] at h1
  simpa using h1

/-- Coprime numbers share no prime: for every `ℓ`, one valuation is zero. -/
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

/-- A positive natural with all prime valuations even is a square. -/
theorem sq_of_even_factorization (n : ℕ) (hn : 0 < n)
    (h : ∀ ℓ, Even (n.factorization ℓ)) : ∃ k, n = k^2 := by
  refine ⟨∏ ℓ ∈ n.factorization.support, ℓ ^ (n.factorization ℓ / 2), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  unfold Finsupp.prod
  apply Finset.prod_congr rfl
  intro ℓ _
  obtain ⟨m, hm⟩ := h ℓ
  rw [← pow_mul, hm]
  congr 1
  omega

/-- The two valuation facts combine: each valuation of `A` is even. -/
theorem even_factorization_of_coprime_mul_sq (A B c : ℕ) (hA : 0 < A) (hB : 0 < B)
    (h : A.Coprime B) (e : A * B = c^2) (ℓ : ℕ) : Even (A.factorization ℓ) := by
  have hs := factorization_mul_eq_sq A B c hA hB e ℓ
  rcases factorization_coprime A B h ℓ with h0 | h0
  · rw [h0]; exact ⟨0, rfl⟩
  · rw [h0, add_zero] at hs; exact ⟨c.factorization ℓ, by omega⟩

theorem splitSquare (A B c : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A.Coprime B) (e : A * B = c^2) :
    ∃ m k : ℕ, A = m^2 ∧ B = k^2 := by
  obtain ⟨m, hm⟩ := sq_of_even_factorization A hA
    (even_factorization_of_coprime_mul_sq A B c hA hB h e)
  obtain ⟨k, hk⟩ := sq_of_even_factorization B hB
    (even_factorization_of_coprime_mul_sq B A c hB hA h.symm (by rw [mul_comm]; exact e))
  exact ⟨m, k, hm, hk⟩

end NTGameSpike
