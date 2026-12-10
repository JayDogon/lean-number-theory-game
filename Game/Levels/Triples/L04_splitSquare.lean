import Game.Levels.Triples.L03_splitHalves

World "Triples"
Level 4
Title "Coprime factors of a square"

Introduction "
If two **coprime** positive natural numbers `A` and `B` satisfy `A * B = c ^ 2`, then each
factor must itself be a square:

    ∃ m k : ℕ, A = m ^ 2 ∧ B = k ^ 2

The proof uses **prime valuations**: for `t > 0`, `t.factorization ℓ` (also written
`Nat.factorization t ℓ`) is the exponent of the prime `ℓ` in `t` (zero for non-primes and
outside the finite support of `t`). Three small library facts express unique factorisation:

1. `factorization_mul_eq_sq`: for every `ℓ`, `A.factorization ℓ + B.factorization ℓ = 2 * c.factorization ℓ`.
2. `factorization_coprime`: since `A.Coprime B`, for every `ℓ` at least one of
   `A.factorization ℓ` or `B.factorization ℓ` is `0`.
3. `sq_of_even_factorization`: if `0 < n` and `∀ ℓ, n.factorization ℓ % 2 = 0`, then
   `∃ k, n = k ^ 2`.

Combine (1) and (2) for an arbitrary `ℓ` (`intro ℓ`) to prove every valuation of `A` is even,
and similarly every valuation of `B` is even; then apply (3) twice.
"

/-- If positive coprime `A, B` satisfy `A * B = c ^ 2`, then both `A` and `B` are squares. -/
TheoremDoc NTGame.splitSquare as "splitSquare" in "Proved here"

namespace NTGame

/-- Coprime positive factors of a square are themselves squares. -/
Statement splitSquare (A B c : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A.Coprime B)
    (e : A * B = c ^ 2) : ∃ m k : ℕ, A = m ^ 2 ∧ B = k ^ 2 := by
  Hint "First prove `hAeven : ∀ ℓ, {A}.factorization ℓ % 2 = 0`. Start with `intro ℓ`, call
  `factorization_mul_eq_sq {A} {B} {c} {hA} {hB} {e} ℓ`, and split
  `factorization_coprime {A} {B} {h} ℓ`."
  Hint (hidden := true) "
  have hAeven : ∀ ℓ, {A}.factorization ℓ % 2 = 0 := by
    intro ℓ
    have hs := factorization_mul_eq_sq {A} {B} {c} {hA} {hB} {e} ℓ
    rcases factorization_coprime {A} {B} {h} ℓ with h0 | h0
    · omega
    · omega"
  have hAeven : ∀ ℓ, A.factorization ℓ % 2 = 0 := by
    intro ℓ
    have hs := factorization_mul_eq_sq A B c hA hB e ℓ
    rcases factorization_coprime A B h ℓ with h0 | h0
    · omega
    · omega
  Hint "Now prove the symmetric statement `hBeven : ∀ ℓ, {B}.factorization ℓ % 2 = 0`."
  have hBeven : ∀ ℓ, B.factorization ℓ % 2 = 0 := by
    intro ℓ
    have hs := factorization_mul_eq_sq A B c hA hB e ℓ
    rcases factorization_coprime A B h ℓ with h0 | h0
    · omega
    · omega
  Hint "Apply `sq_of_even_factorization` to `{A}` and to `{B}` to obtain `m` and `k`."
  Hint (hidden := true) "
  obtain ⟨m, hm⟩ := sq_of_even_factorization {A} {hA} hAeven
  obtain ⟨k, hk⟩ := sq_of_even_factorization {B} {hB} hBeven
  exact ⟨m, k, hm, hk⟩"
  obtain ⟨m, hm⟩ := sq_of_even_factorization A hA hAeven
  obtain ⟨k, hk⟩ := sq_of_even_factorization B hB hBeven
  exact ⟨m, k, hm, hk⟩

end NTGame

Conclusion "
Every prime dividing `A * B = c ^ 2` appears to an even total power, and coprimality prevents
any prime from splitting across `A` and `B`. So each factor inherits all of its prime powers
with even exponents and must be a square.

Why did we require `0 < A` and `0 < B`? For `0 * B = 0 ^ 2`, `B` can be anything at all
(say `B = 3`), not a square — `Nat.factorization 0 = 0` carries no information about `0`.
"

NewDefinition Nat.factorization
NewTheorem NTGame.factorization_mul_eq_sq NTGame.factorization_coprime
  NTGame.sq_of_even_factorization
