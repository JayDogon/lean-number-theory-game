import GameApi
import Game.Lib.CastOrder
import Game.Lib.BoxTools

/-! # `Game.Doc.LatticeCards`: world-local documentation cards for W8 (`Lattice`).

Documents definitions and **Library** theorems introduced in W8 (`Lattice`). Does not
duplicate global docs, W2/W3 docs, W5 (`ClockCards`) docs (`ZMod`, `Root`,
`zmod_intCast_eq_zero_iff_dvd`, `prime_odd_of_ne_two`, `letI`, `change`, `simpa`, `ext`),
or W7 (`TriplesCards`) docs (`Q`, `Rep`, `norm_num`, `nlinarith`, `unfold`, `let`).
-/

/-! ### Definitions introduced in W8 -/

/--
**Integer square root (`Nat.sqrt`).** For `n : ℕ`, `Nat.sqrt n` is the floor of `√n`: the
largest natural number `s` with `s ^ 2 ≤ n`.

**Example.** `Nat.sqrt 13 = 3`, because `3 ^ 2 = 9 ≤ 13 < 16 = 4 ^ 2`.
-/
DefinitionDoc Nat.sqrt as "Nat.sqrt" in "Finite counting"

/--
**Bounded natural type (`Fin n`).** The finite type `{0, 1, …, n - 1}` of cardinality `n`.
An element `i : Fin n` carries its underlying natural number `i.val : ℕ` together with its
bound `i.isLt : i.val < n`.

**Example.** `Fin 4` has the four elements `0, 1, 2, 3`, each satisfying `i.val < 4`.
-/
DefinitionDoc Fin as "Fin" in "Finite counting"

/--
**Cartesian product (`α × β`).** The type of ordered pairs `(x, y)` with `x : α` and `y : β`.
For a pair `U : α × β`, its components are `U.1 : α` and `U.2 : β`. Two pairs with equal
components are equal (`prod_eq_of_components`).

**Example.** `Fin 4 × Fin 4` has `4 * 4 = 16` pairs `(i, j)`.
-/
DefinitionDoc Prod as "×" in "Finite counting"

/--
**Thue's square box (`Box s`).** Abbreviation for `Fin (s + 1) × Fin (s + 1)`: the
`(s + 1) × (s + 1)` grid of integer pairs `{0, …, s} × {0, …, s}`, including the corner
`(s, s)`. Its cardinality is `(s + 1) * (s + 1) = (s + 1) ^ 2`.

**Example.** For `p = 13`, `s = Nat.sqrt 13 = 3`, and `Box 3 = Fin 4 × Fin 4` has `16 > 13`
grid points.
-/
DefinitionDoc NTGame.Box as "Box" in "Finite counting"

/--
**Collision key (`key p r U`).** For `r : ZMod p` and `U : Box s`,

    key p r U := ((U.1.val : ℕ) : ZMod p) - r * ((U.2.val : ℕ) : ZMod p)

the residue class `i - r * j` in `ZMod p`. Two distinct points `U ≠ V` with the same key
have coordinate differences `a = U.1 - V.1`, `b = U.2 - V.2` satisfying `(a : ZMod p) = r * b`.

**Example.** For `p = 13, r = 5`: `key 13 5 (0, 0) = 0` and `key 13 5 (2, 3) = 2 - 15 = 0`.
-/
DefinitionDoc NTGame.key as "key" in "Finite counting"

/--
**Finite cardinality (`Fintype.card α`).** The number of elements of a finite type `α` as a
natural number.

**Example.** `Fintype.card (Fin 5) = 5`, and `Fintype.card (Fin 3 × Fin 4) = 12`.
-/
DefinitionDoc Fintype.card as "Fintype.card" in "Finite counting"

/-! ### Library theorems — W8.1 (`primeBetweenSquares`) -/

/--
**Library.** `nat_sqrt_sq_le n : (Nat.sqrt n) ^ 2 ≤ n`: the square of the floor square root
never exceeds `n`.

**Example.** `nat_sqrt_sq_le 10 : (Nat.sqrt 10) ^ 2 ≤ 10`.
-/
TheoremDoc NTGame.nat_sqrt_sq_le as "nat_sqrt_sq_le" in "Library"

/--
**Library.** `nat_lt_succ_sqrt_sq n : n < (Nat.sqrt n + 1) ^ 2`: adding `1` to `Nat.sqrt n`
strictly overshoots `n` when squared.

**Example.** `nat_lt_succ_sqrt_sq 13 : 13 < (Nat.sqrt 13 + 1) ^ 2`.
-/
TheoremDoc NTGame.nat_lt_succ_sqrt_sq as "nat_lt_succ_sqrt_sq" in "Library"

/--
**Library.** `nat_sqrt_lt_self n (hn : 1 < n) : Nat.sqrt n < n`: every natural number
greater than `1` is strictly larger than its integer square root.

**Example.** For `n = 5`, `Nat.sqrt 5 = 2 < 5`.
-/
TheoremDoc NTGame.nat_sqrt_lt_self as "nat_sqrt_lt_self" in "Library"

/--
**Library.** `prime_one_lt p (hp : p.Prime) : 1 < p`: every prime is strictly greater than `1`.

**Example.** Given `hp : p.Prime`, `prime_one_lt p hp : 1 < p`.
-/
TheoremDoc NTGame.prime_one_lt as "prime_one_lt" in "Library"

/--
**Library.** `prime_dvd_eq_one_or_self p d (hp : p.Prime) (hd : d ∣ p) : d = 1 ∨ d = p`:
the only natural divisors of a prime `p` are `1` and `p`.

**Example.** If `p` is prime and `d ∣ p`, `rcases prime_dvd_eq_one_or_self p d hp hd with h | h`
splits into `d = 1` and `d = p`.
-/
TheoremDoc NTGame.prime_dvd_eq_one_or_self as "prime_dvd_eq_one_or_self" in "Library"

/-! ### Library theorems — W8.2 (`boxCollision`) -/

/--
**Library.** `fact_prime p : p.Prime` when `[Fact p.Prime]` is in the context (unpacks
`Fact.out`). Use it to pass `p.Prime` to theorems like `primeBetweenSquares`.

**Example.** Under `[Fact p.Prime]`, `primeBetweenSquares p (fact_prime p)` gives the strict
square bounds for `p`.
-/
TheoremDoc NTGame.fact_prime as "fact_prime" in "Library"

/--
**Library.** `card_fin_eq n : Fintype.card (Fin n) = n`: `Fin n` has `n` elements.

**Example.** `rw [card_fin_eq]` simplifies `Fintype.card (Fin 4)` to `4`.
-/
TheoremDoc NTGame.card_fin_eq as "card_fin_eq" in "Library"

/--
**Library.** `card_prod_eq α β : Fintype.card (α × β) = Fintype.card α * Fintype.card β`:
the size of a product is the product of the sizes.

**Example.** `rw [card_prod_eq]` turns `Fintype.card (Fin 4 × Fin 4)` into
`Fintype.card (Fin 4) * Fintype.card (Fin 4)`.
-/
TheoremDoc NTGame.card_prod_eq as "card_prod_eq" in "Library"

/--
**Library.** `card_zmod_eq p : Fintype.card (ZMod p) = p` (for nonzero `p`, automatic under
`[Fact p.Prime]`).

**Example.** `rw [card_zmod_eq]` simplifies `Fintype.card (ZMod p)` to `p`.
-/
TheoremDoc NTGame.card_zmod_eq as "card_zmod_eq" in "Library"

/--
**Library (finite pigeonhole).** `pigeonhole_card_lt f h : ∃ x y, x ≠ y ∧ f x = f y` from
`f : α → β` and `h : Fintype.card β < Fintype.card α`. When a finite domain is strictly
larger than the codomain, two distinct inputs collide under `f`.

**Example.** If `h : Fintype.card (Fin 3) < Fintype.card (Fin 4)` and `f : Fin 4 → Fin 3`,
then `pigeonhole_card_lt f h` yields `x ≠ y` with `f x = f y`.
-/
TheoremDoc NTGame.pigeonhole_card_lt as "pigeonhole_card_lt" in "Library"

/-! ### Library theorems — W8.3 (`shortVector`) -/

/--
**Library.** `fin_diff_abs_le i j : |(i.val : ℤ) - (j.val : ℤ)| ≤ (s : ℤ)` for
`i j : Fin (s + 1)`: subtracting two integers in `{0, …, s}` lands in `[-s, s]`.

**Example.** For `i j : Fin 4`, `|(i.val : ℤ) - (j.val : ℤ)| ≤ 3`.
-/
TheoremDoc NTGame.fin_diff_abs_le as "fin_diff_abs_le" in "Library"

/--
**Library.** `fin_eq_of_intCast_sub_eq_zero h : i = j` from
`h : (i.val : ℤ) - (j.val : ℤ) = 0` on `i j : Fin n`.

**Example.** If `(U.1.val : ℤ) - (V.1.val : ℤ) = 0`, then `U.1 = V.1`.
-/
TheoremDoc NTGame.fin_eq_of_intCast_sub_eq_zero as "fin_eq_of_intCast_sub_eq_zero" in "Library"

/--
**Library.** `prod_eq_of_components h1 h2 : U = V` from `h1 : U.1 = V.1` and
`h2 : U.2 = V.2`.

**Example.** To prove two grid points `U V : Box s` are equal, prove `U.1 = V.1` and
`U.2 = V.2` and apply `prod_eq_of_components`.
-/
TheoremDoc NTGame.prod_eq_of_components as "prod_eq_of_components" in "Library"

/--
**Library.** `zmod_cast_sub_eq p x y : (((x : ℤ) - (y : ℤ) : ℤ) : ZMod p) = (x : ZMod p) - (y : ZMod p)`:
casting a signed difference of naturals into `ZMod p` equals the difference of their casts.

**Example.** `rw [zmod_cast_sub_eq]` turns `(((i : ℤ) - (j : ℤ) : ℤ) : ZMod p)` into
`(i : ZMod p) - (j : ZMod p)`.
-/
TheoremDoc NTGame.zmod_cast_sub_eq as "zmod_cast_sub_eq" in "Library"

/-! ### Library theorems — W8.5 (`smallMultiple`, from `CastOrder` & `BoxTools`) -/

/--
**Library.** `sq_le_sq_of_abs_le x s (h : |x| ≤ s) : x ^ 2 ≤ s ^ 2` on `ℤ`.

**Example.** From `ha : |a| ≤ (s : ℤ)`, `sq_le_sq_of_abs_le a s ha : a ^ 2 ≤ (s : ℤ) ^ 2`.
-/
TheoremDoc NTGame.sq_le_sq_of_abs_le as "sq_le_sq_of_abs_le" in "Library"

/--
**Library.** `sq_nonneg' x : 0 ≤ x ^ 2` on `ℤ`: every integer square is nonnegative.

**Example.** `sq_nonneg' b : 0 ≤ b ^ 2`.
-/
TheoremDoc NTGame.sq_nonneg' as "sq_nonneg'" in "Library"

/--
**Library.** `sq_pos_of_ne_zero' x (h : x ≠ 0) : 0 < x ^ 2` on `ℤ`: every nonzero integer
has a strictly positive square.

**Example.** From `ha : a ≠ 0`, `sq_pos_of_ne_zero' a ha : 0 < a ^ 2`.
-/
TheoremDoc NTGame.sq_pos_of_ne_zero' as "sq_pos_of_ne_zero'" in "Library"

/--
**Library.** `mul_pos' a b (ha : 0 < a) (hb : 0 < b) : 0 < a * b` on `ℤ`: the product of
two positive integers is positive.

**Example.** From `hd : 0 < d` and `hb : 0 < b ^ 2`, `mul_pos' d (b ^ 2) hd hb : 0 < d * b ^ 2`.
-/
TheoremDoc NTGame.mul_pos' as "mul_pos'" in "Library"

/--
**Library.** `mul_le_mul_of_nonneg_left' a b c (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c`
on `ℤ`: multiplying a weak inequality on the left by a nonnegative integer preserves `≤`.

**Example.** With `hd : 0 ≤ d` and `h : b ^ 2 ≤ s ^ 2`,
`mul_le_mul_of_nonneg_left' d (b ^ 2) (s ^ 2) h hd : d * b ^ 2 ≤ d * s ^ 2`.
-/
TheoremDoc NTGame.mul_le_mul_of_nonneg_left' as "mul_le_mul_of_nonneg_left'" in "Library"

/--
**Library.** `mul_lt_mul_of_pos_left' c x y (hc : 0 < c) (h : x < y) : c * x < c * y` on
`ℤ`: multiplying a strict inequality on the left by a positive integer preserves `<`.

**Example.** With `h : s ^ 2 < p` and `hc : 0 < d + 1`,
`mul_lt_mul_of_pos_left' (d + 1) (s ^ 2) p hc h : (d + 1) * s ^ 2 < (d + 1) * p`.
-/
TheoremDoc NTGame.mul_lt_mul_of_pos_left' as "mul_lt_mul_of_pos_left'" in "Library"

/--
**Library.** `lt_of_mul_lt_mul_left' t a b (ht : 0 < t) (h : t * a < t * b) : a < b` on `ℤ`:
cancel a positive common left factor from a strict inequality.

**Example.** From `(p : ℤ) * m < (p : ℤ) * (d + 1)` and `0 < (p : ℤ)`,
`lt_of_mul_lt_mul_left'` concludes `m < d + 1`.
-/
TheoremDoc NTGame.lt_of_mul_lt_mul_left' as "lt_of_mul_lt_mul_left'" in "Library"

/--
**Library.** `natCast_lt_natCast (h : a < b) : (a : ℤ) < (b : ℤ)`: lifts a strict inequality
from `ℕ` to `ℤ`.

**Example.** From `h : s ^ 2 < p` on `ℕ`, `natCast_lt_natCast h` gives `((s ^ 2 : ℕ) : ℤ) < p`.
-/
TheoremDoc NTGame.natCast_lt_natCast as "natCast_lt_natCast" in "Library"
