import GameApi
import Game.Lib.Forms
import Game.Lib.ResidueTools
import Game.Lib.HalvesValuations

/-! Cards introduced in World 7 (The right triangle workshop).

World-local documentation placed before the statements that use it. Does not duplicate global
cards (`rfl exact intro apply rw use refine obtain rcases calc have`, `Dvd`, `Nat.mul_comm`,
`Nat.mul_assoc`) or W2/W3 cards. -/

-- =======================================================================================
-- Tactics
-- =======================================================================================

/--
`norm_num` simplifies and closes goals involving **closed** numerical literals (such as
`3 ^ 2 % 4 = 1` or `2 * 5 + 1 = 11`). It does not prove statements with unknown variables.

**Example.** After substituting `x % 4 = 3`, `norm_num` closes `(3 : ℤ) ^ 2 % 4 = 1`.
-/
TacticDoc norm_num in "Logic" insert "norm_num"

/--
`nlinarith [h1, h2, ...]` is a nonlinear extension of `linarith` that combines linear
inequalities together with products of **explicitly supplied** bounds. Supply the relevant
hypotheses in brackets rather than expecting it to guess signs.

**Example.** With `ha : 0 < a` and `hab : a < b`, `nlinarith` closes `a ^ 2 < b ^ 2`.
-/
TacticDoc nlinarith in "Logic" insert "nlinarith [$+]"


/--
`unfold name` replaces a defined constant `name` in the goal by its defining body. Use
`unfold name at h` to unfold inside a hypothesis `h`.

**Example.** When the goal mentions `Q d a b`, `unfold Q` replaces it by `a ^ 2 + d * b ^ 2`.
-/
TacticDoc unfold in "Logic" insert "unfold $+"

-- =======================================================================================
-- Definitions
-- =======================================================================================

/--
**Primitive Pythagorean triple.** For natural numbers `x, y, z`,

    T x y z   means   x ^ 2 + y ^ 2 = z ^ 2 ∧ x.Coprime y

a right-triangle equation together with coprime legs. In World 7 we restrict to positive legs
`0 < x`, `0 < y`; `(3, 4, 5)` and `(4, 3, 5)` satisfy `T`, while `(6, 8, 10)` does not because
`Nat.gcd 6 8 = 2`.
-/
DefinitionDoc NTGame.T as "T" in "Forms"

/--
**Euclid parameters.** For natural numbers `m, k`,

    Params m k   means   0 < k ∧ k < m ∧ m.Coprime k ∧ m % 2 ≠ k % 2

two positive coprime parameters of opposite parity with `k < m`.

**Example.** `(m, k) = (2, 1)` satisfies `Params 2 1` and generates `(3, 4, 5)`.
-/
DefinitionDoc NTGame.Params as "Params" in "Forms"

/--
**Swappable legs.** For natural numbers `x, y, m, k`,

    Legs x y m k   means   (x = m^2 - k^2 ∧ y = 2*m*k) ∨ (y = m^2 - k^2 ∧ x = 2*m*k)

saying that `(x, y)` are the two Euclid legs in either order.

**Example.** Both `(3, 4)` and `(4, 3)` satisfy `Legs x y 2 1`.
-/
DefinitionDoc NTGame.Legs as "Legs" in "Forms"

/--
**Prime valuation.** `Nat.factorization n ℓ` (written `n.factorization ℓ`) is the exponent of
the prime `ℓ` in the prime factorisation of `n` (and `0` if `ℓ` is not prime or `n = 0`).
Only finitely many primes have nonzero valuation.

**Example.** `(12 : ℕ).factorization 2 = 2`, `(12 : ℕ).factorization 3 = 1`, and
`(12 : ℕ).factorization 5 = 0`.
-/
DefinitionDoc Nat.factorization as "Nat.factorization" in "Divisibility"

/--
**Binary quadratic form.** For integers `d, a, b`,

    Q d a b   :=   a ^ 2 + d * b ^ 2

the norm form of discriminant coefficient `d`. It is defined for *any* integer `d` (positive
or negative); later worlds use `d = 1, 2, 3`.

**Example.** `Q 1 2 3 = 2 ^ 2 + 1 * 3 ^ 2 = 13`; `Q 2 3 1 = 11`.
-/
DefinitionDoc NTGame.Q as "Q" in "Forms"

/--
**Represented natural.** For an integer `d` and a natural number `p`,

    Rep d p   means   ∃ a b : ℤ, Q d a b = (p : ℤ)

saying `p` is of the form `a ^ 2 + d * b ^ 2` for integers `a, b`.

**Example.** `Rep 1 13` holds with witnesses `a = 2, b = 3`.
-/
DefinitionDoc NTGame.Rep as "Rep" in "Forms"

-- =======================================================================================
-- Library Theorems — ResidueTools
-- =======================================================================================

/--
**Library.** `int_emod_four_cases x : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3`:
every integer (including negative ones) has Euclidean remainder `0, 1, 2`, or `3` modulo `4`.

**Example.** `rcases int_emod_four_cases a with h | h | h | h` splits into the four residue
classes mod `4`.
-/
TheoremDoc NTGame.int_emod_four_cases as "int_emod_four_cases" in "Library"

/--
**Library.** `int_sq_emod x m : x ^ 2 % m = (x % m) ^ 2 % m`: the remainder of a square
modulo `m` depends only on the remainder of the base modulo `m`.

**Example.** `rw [int_sq_emod a 4]` reduces `a ^ 2 % 4` to `(a % 4) ^ 2 % 4`.
-/
TheoremDoc NTGame.int_sq_emod as "int_sq_emod" in "Library"

/--
**Library.** `int_add_emod x y m : (x + y) % m = (x % m + y % m) % m`: remainder of a sum
modulo `m` on `ℤ`.

**Example.** `rw [int_add_emod u v 4]` replaces `(u + v) % 4` with `(u % 4 + v % 4) % 4`.
-/
TheoremDoc NTGame.int_add_emod as "int_add_emod" in "Library"

/--
**Library.** `natCast_sq_emod_four n : ((n ^ 2 % 4 : ℕ) : ℤ) = (n : ℤ) ^ 2 % 4`: translates
a natural square modulo `4` to an integer square modulo `4` so `squaresAtFour` applies to
natural numbers.

**Example.** From `(n : ℤ) ^ 2 % 4 = 0`, rewriting with `← natCast_sq_emod_four n` gives
`n ^ 2 % 4 = 0`.
-/
TheoremDoc NTGame.natCast_sq_emod_four as "natCast_sq_emod_four" in "Library"

/--
**Library.** `nat_mod_two_cases n : n % 2 = 0 ∨ n % 2 = 1`: every natural number is even or
odd.

**Example.** `rcases nat_mod_two_cases k with hk | hk` splits into `k % 2 = 0` and `k % 2 = 1`.
-/
TheoremDoc NTGame.nat_mod_two_cases as "nat_mod_two_cases" in "Library"

/--
**Library.** `nat_add_mod a b m : (a + b) % m = (a % m + b % m) % m`: remainder of a sum on
`ℕ`.

**Example.** `rw [nat_add_mod a b 2]` reduces `(a + b) % 2` to `(a % 2 + b % 2) % 2`.
-/
TheoremDoc NTGame.nat_add_mod as "nat_add_mod" in "Library"

/--
**Library.** `nat_sq_mod_two n : n ^ 2 % 2 = n % 2`: squaring preserves parity on `ℕ`.

**Example.** `rw [nat_sq_mod_two a]` turns `a ^ 2 % 2` into `a % 2`.
-/
TheoremDoc NTGame.nat_sq_mod_two as "nat_sq_mod_two" in "Library"

/--
**Library.** `odd_sq_mod_four n (h : n % 2 = 1) : n ^ 2 % 4 = 1`: the square of any odd
natural number is `1` modulo `4` (reading the odd rows `1, 3` of the mod-`4` square table).

**Example.** With `h : a % 2 = 1`, `odd_sq_mod_four a h : a ^ 2 % 4 = 1`.
-/
TheoremDoc NTGame.odd_sq_mod_four as "odd_sq_mod_four" in "Library"

/--
**Library.** `dvd_two_of_mod_two_eq_zero n (h : n % 2 = 0) : 2 ∣ n`: an even natural number
is divisible by `2`.

**Example.** With `h : a % 2 = 0`, `dvd_two_of_mod_two_eq_zero a h : 2 ∣ a`.
-/
TheoremDoc NTGame.dvd_two_of_mod_two_eq_zero as "dvd_two_of_mod_two_eq_zero" in "Library"

/--
**Library.** `mod_two_eq_zero_of_dvd_two n (h : 2 ∣ n) : n % 2 = 0`: a multiple of `2` has
remainder `0` modulo `2`.

**Example.** With `h : 2 ∣ a`, `mod_two_eq_zero_of_dvd_two a h : a % 2 = 0`.
-/
TheoremDoc NTGame.mod_two_eq_zero_of_dvd_two as "mod_two_eq_zero_of_dvd_two" in "Library"

-- =======================================================================================
-- Library Theorems — HalvesValuations
-- =======================================================================================

/--
**Library.** `halves x z (hx : x % 2 = 1) (hz : z % 2 = 1) (hlt : x < z)` gives the six
exact-half facts for `A = (z + x) / 2` and `B = (z - x) / 2`:

    0 < B ∧ B < A ∧ z = A + B ∧ x = A - B ∧ 2 * A = z + x ∧ 2 * B = z - x

This handles only the linear arithmetic of exact halves; it says nothing about squares or
coprimality.

**Example.** For `x = 3, z = 5`, `A = 4, B = 1`, with `5 = 4 + 1` and `3 = 4 - 1`.
-/
TheoremDoc NTGame.halves as "halves" in "Library"

/--
**Library.** `factorization_mul_eq_sq A B c (hA : 0 < A) (hB : 0 < B) (e : A * B = c ^ 2) ℓ :
A.factorization ℓ + B.factorization ℓ = 2 * c.factorization ℓ`:
valuation additivity on a product plus doubling on a square.

**Example.** For `4 * 9 = 6 ^ 2` at `ℓ = 2`: `2 + 0 = 2 * 1`.
-/
TheoremDoc NTGame.factorization_mul_eq_sq as "factorization_mul_eq_sq" in "Library"

/--
**Library.** `factorization_coprime A B (h : A.Coprime B) ℓ :
A.factorization ℓ = 0 ∨ B.factorization ℓ = 0`:
coprime numbers share no prime factor, so for each `ℓ` at least one valuation vanishes.

**Example.** For `A = 4, B = 9` at `ℓ = 3`: `4.factorization 3 = 0`.
-/
TheoremDoc NTGame.factorization_coprime as "factorization_coprime" in "Library"

/--
**Library.** `sq_of_even_factorization n (hn : 0 < n) (h : ∀ ℓ, n.factorization ℓ % 2 = 0) :
∃ k, n = k ^ 2`:
if every prime valuation of a positive natural number `n` is even, then `n` is a square
(taking `k = ∏ ℓ, ℓ ^ (v_ℓ(n) / 2)`).

**Example.** For `n = 36`, `v_2 = 2, v_3 = 2` are both even, giving `k = 6`.
-/
TheoremDoc NTGame.sq_of_even_factorization as "sq_of_even_factorization" in "Library"

/--
**Library.** `lt_of_sq_lt_sq a b (h : a ^ 2 < b ^ 2) : a < b`: squaring on `ℕ` reflects `<`.

**Example.** From `a ^ 2 < b ^ 2`, `lt_of_sq_lt_sq a b h : a < b`.
-/
TheoremDoc NTGame.lt_of_sq_lt_sq as "lt_of_sq_lt_sq" in "Library"

/--
**Library.** `sq_le_sq_of_le a b (h : a ≤ b) : a ^ 2 ≤ b ^ 2`: squaring on `ℕ` preserves `≤`.

**Example.** From `k ≤ m`, `sq_le_sq_of_le k m h : k ^ 2 ≤ m ^ 2`.
-/
TheoremDoc NTGame.sq_le_sq_of_le as "sq_le_sq_of_le" in "Library"

/--
**Library.** `eq_of_sq_eq_sq a b (h : a ^ 2 = b ^ 2) : a = b`: squaring is injective on `ℕ`.

**Example.** From `c ^ 2 = (m * k) ^ 2`, `eq_of_sq_eq_sq c (m * k) h : c = m * k`.
-/
TheoremDoc NTGame.eq_of_sq_eq_sq as "eq_of_sq_eq_sq" in "Library"

/--
**Library.** `pos_of_sq_pos a (h : 0 < a ^ 2) : 0 < a`: a natural with a positive square is
positive.

**Example.** From `0 < k ^ 2`, `pos_of_sq_pos k h : 0 < k`.
-/
TheoremDoc NTGame.pos_of_sq_pos as "pos_of_sq_pos" in "Library"

/--
**Library.** `coprime_symm a b (h : a.Coprime b) : b.Coprime a`: coprimality is symmetric.

**Example.** With `h : x.Coprime y`, `coprime_symm x y h : y.Coprime x`.
-/
TheoremDoc NTGame.coprime_symm as "coprime_symm" in "Library"

/--
**Library.** `gcd_pos_of_pos_right a b (hb : 0 < b) : 0 < Nat.gcd a b`: the gcd with a positive
number is positive.

**Example.** With `hB : 0 < B`, `gcd_pos_of_pos_right A B hB : 0 < Nat.gcd A B`.
-/
TheoremDoc NTGame.gcd_pos_of_pos_right as "gcd_pos_of_pos_right" in "Library"

/--
**Library.** `prime_two_le p (hp : p.Prime) : 2 ≤ p`: every prime is at least `2`.

**Example.** With `hp : p.Prime`, `prime_two_le p hp : 2 ≤ p`.
-/
TheoremDoc NTGame.prime_two_le as "prime_two_le" in "Library"

/--
**Library.** `Nat.add_comm a b : a + b = b + a`: addition of natural numbers is commutative.

**Example.** `rw [Nat.add_comm]` turns `x ^ 2 + y ^ 2` into `y ^ 2 + x ^ 2`.
-/
TheoremDoc Nat.add_comm as "Nat.add_comm" in "Library"
