import GameApi
import Game.Lib.ClockTools
import Game.Lib.FiniteTools

/-! # `Game.Doc.ClockCards`: world-local cards for W5 (`Clock`).

Documents tactics, definitions, and **Library** theorems introduced in W5 (`Clock`).
Never duplicates global docs (`Game/Doc/{Tactics,Definitions,Theorems}.lean`) or
W2–W3 docs (`constructor`, `omega`, `ring`, `left`, `right`, `by_cases`, `by_contra`,
`exfalso`, `let`, `push_cast`, `linarith`, `Nat.mod_add_div`, `Nat.mod_lt`, `Nat.Prime.two_le`).
-/

/-! ### Tactics introduced in W5 -/

/--
`change T` replaces the goal with a definitionally equal type `T`.
Use `change T at h` to rewrite the type of hypothesis `h` to a definitionally equal type.

**Example.** When the goal is `((fun x => x + 1) 2) = 3`, `change 2 + 1 = 3` makes the
expression explicit without changing its meaning.
-/
TacticDoc change in "Clock" insert "change $+"

/--
`simpa only [lemmas] using h` simplifies the goal and hypothesis `h` using *only* the listed
cards, then closes the goal with `h`. Never use bare `simpa` without `only [...]`.

**Example.** With `h : 1 * x = y`, `simpa only [one_mul] using h` closes the goal `x = y`.
-/
TacticDoc simpa in "Clock" insert "simpa only [$+] using $+"

/--
`letI : Typeclass := proof` registers a local typeclass instance (such as `Fact p.Prime`)
inside a proof so Lean can synthesize field, finite-cardinality, or `NeZero` instances from
an ordinary hypothesis `hp : p.Prime`.

**Example.** Given `hp : p.Prime`, writing `letI : Fact p.Prime := ⟨hp⟩` enables `ZMod p`
field operations and `(ZMod p)ˣ` cardinality lemmas inside the current proof.
-/
TacticDoc «letI» in "Clock" insert "letI : Fact $+ := ⟨$+⟩"

/--
`ext` proves two compound objects (such as functions, pairs, or units) are equal by proving
their components or values agree.

**Example.** To prove two functions `f g : ℕ → ℕ` are equal, `ext n` changes the goal to
`f n = g n`.
-/
TacticDoc ext in "Clock" insert "ext"

/-! ### Definitions introduced in W5 -/

/--
**Modular integers (`ZMod m`).** The ring of integers modulo `m`: arithmetic wraps around a
clock of size `m`. For `a : ℤ`, `(a : ZMod m)` is its residue class modulo `m`.

* When `p` is prime (given as `[Fact p.Prime]`), `ZMod p` is a **finite field** of size `p`:
  every nonzero residue has a multiplicative inverse, and `x * y = 0` forces `x = 0` or `y = 0`.
* For composite `m` (e.g. `ZMod 4` or `ZMod 6`), `ZMod m` is still a commutative ring, just not a field.

**Example.** In `ZMod 5`, `(7 : ZMod 5) = (2 : ZMod 5)` because `5 ∣ 2 - 7`.
-/
DefinitionDoc ZMod as "ZMod" in "Clock"

/--
**Units (`Rˣ`).** The group of invertible elements of a ring or monoid `R`. For a prime `p`,
`(ZMod p)ˣ` is the group of nonzero residues modulo `p` under multiplication, with `p - 1`
elements.

* Build a unit from a nonzero `a : ZMod p` with `Units.mk0 a ha`.
* Project a unit `u : (ZMod p)ˣ` back to `ZMod p` with the coercion `(u : ZMod p)` (printed `↑u`).
* Every unit `u` has a multiplicative inverse `u⁻¹`.

**Example.** In `(ZMod 5)ˣ`, the unit `2` has inverse `3`, since `2 * 3 = 1` in `ZMod 5`.
-/
DefinitionDoc Units as "Rˣ" in "Clock"

/--
**Bijection / Equivalence (`α ≃ β`).** A two-sided invertible map between types `α` and `β`.
Construct one with:

    Equiv.mk toFun invFun left_inv right_inv

where `toFun : α → β`, `invFun : β → α`, `left_inv : ∀ x, invFun (toFun x) = x`, and
`right_inv : ∀ y, toFun (invFun y) = y`.

**Example.** Negation on `ℤ` is `Equiv.mk (fun x => -x) (fun x => -x) neg_neg neg_neg : ℤ ≃ ℤ`.
-/
DefinitionDoc Equiv as "≃" in "Clock"

/--
**Construct a bijection (`Equiv.mk`).** Builds an equivalence `α ≃ β` from a forward map
`toFun : α → β`, an inverse map `invFun : β → α`, and proofs of both cancellation laws
`∀ x, invFun (toFun x) = x` and `∀ y, toFun (invFun y) = y`.

**Example.** Swapping pair entries:
`Equiv.mk (fun p : ℕ × ℕ => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)`.
-/
DefinitionDoc Equiv.mk as "Equiv.mk" in "Clock"

/--
**Lift a nonzero element to a unit (`Units.mk0`).** Given a nonzero element `a : G`
(`ha : a ≠ 0`) in a field (such as `ZMod p` for prime `p`), `Units.mk0 a ha : Gˣ` is the
corresponding unit, with underlying value `a` (`units_val_mk0`).

**Example.** Given `ha : (3 : ZMod 5) ≠ 0`, `Units.mk0 (3 : ZMod 5) ha` lives in `(ZMod 5)ˣ`.
-/
DefinitionDoc Units.mk0 as "Units.mk0" in "Clock"

/--
**Typeclass fact (`Fact P`).** A single-field wrapper carrying a proof of a proposition `P`
(such as `p.Prime`) as a **typeclass instance** `[Fact P]`, so Lean can automatically find it
when synthesizing finite-field or cardinality structure for `ZMod p`.

* Extract the plain hypothesis from `[Fact P]` with `Fact.out : P`.
* Promote a plain hypothesis `hp : p.Prime` to an instance inside a proof with
  `letI : Fact p.Prime := ⟨hp⟩`.

**Example.** Given `hp : p.Prime`, writing `letI : Fact p.Prime := ⟨hp⟩` enables
`zmod_card_units p` and `fermat p` inside the current proof.
-/
DefinitionDoc Fact as "Fact" in "Clock"

/-! ### Library theorems introduced in W5.1–W5.3 -/

/--
**Library.** `zmod_intCast_eq_iff_modEq a b m : (a : ZMod m) = (b : ZMod m) ↔ a ≡ b [ZMOD (m : ℤ)]`.
Equality of integer casts in `ZMod m` is equivalent to integer congruence modulo `m`.

**Example.** `rw [zmod_intCast_eq_iff_modEq]` turns `(10 : ZMod 3) = (1 : ZMod 3)` into
`10 ≡ 1 [ZMOD (3 : ℤ)]`.
-/
TheoremDoc NTGame.zmod_intCast_eq_iff_modEq as "zmod_intCast_eq_iff_modEq" in "Library"

/--
**Library.** `int_modEq_iff_dvd a b n : a ≡ b [ZMOD n] ↔ n ∣ b - a`.
Integer congruence `a ≡ b [ZMOD n]` means `n` divides the signed difference `b - a`.
Watch the order: `b - a`, not `a - b`.

**Example.** `rw [int_modEq_iff_dvd]` turns `2 ≡ 14 [ZMOD 4]` into `4 ∣ 14 - 2`.
-/
TheoremDoc NTGame.int_modEq_iff_dvd as "int_modEq_iff_dvd" in "Library"

/--
**Library.** `zmod_intCast_eq_zero_iff_dvd a m : (a : ZMod m) = 0 ↔ (m : ℤ) ∣ a`.
An integer casts to `0` on the `m`-clock exactly when `(m : ℤ)` divides it.
This is the `b = 0` specialization of `sameClock`.

**Example.** `(12 : ZMod 4) = 0` rewrites via `zmod_intCast_eq_zero_iff_dvd` to `(4 : ℤ) ∣ 12`.
-/
TheoremDoc NTGame.zmod_intCast_eq_zero_iff_dvd as "zmod_intCast_eq_zero_iff_dvd" in "Library"

/--
**Library.** `zmod_natCast_eq_zero_iff_dvd a m : (a : ZMod m) = 0 ↔ m ∣ a`.
A natural number casts to `0` on the `m`-clock exactly when `m` divides it.

**Example.** `(15 : ZMod 5) = 0` rewrites via `zmod_natCast_eq_zero_iff_dvd` to `5 ∣ 15`.
-/
TheoremDoc NTGame.zmod_natCast_eq_zero_iff_dvd as "zmod_natCast_eq_zero_iff_dvd" in "Library"

/--
**Library.** `prod_reindex_equiv e f : (∏ a : α, f (e a)) = ∏ b : β, f b`.
Reindexing a finite product along any bijection `e : α ≃ β` does not change the product
(in a commutative monoid). Works over any finite type; if `α` is empty, the empty product is `1`.

**Example.** If `e : Fin 3 ≃ Fin 3` swaps `0` and `1`, then `(∏ i, g (e i)) = ∏ i, g i`.
-/
TheoremDoc NTGame.prod_reindex_equiv as "prod_reindex_equiv" in "Library"

/--
**Library.** `units_inv_mul_cancel_left u v : u⁻¹ * (u * v) = v`.
Multiplying on the left by `u⁻¹` undoes multiplying on the left by `u` in any group of units.

**Example.** For `u v : (ZMod 7)ˣ`, `units_inv_mul_cancel_left u v` proves `u⁻¹ * (u * v) = v`.
-/
TheoremDoc NTGame.units_inv_mul_cancel_left as "units_inv_mul_cancel_left" in "Library"

/--
**Library.** `units_mul_inv_cancel_left u v : u * (u⁻¹ * v) = v`.
Multiplying on the left by `u` undoes multiplying on the left by `u⁻¹` in any group of units.

**Example.** For `u v : (ZMod 7)ˣ`, `units_mul_inv_cancel_left u v` proves `u * (u⁻¹ * v) = v`.
-/
TheoremDoc NTGame.units_mul_inv_cancel_left as "units_mul_inv_cancel_left" in "Library"

/--
**Library.** `prod_mul_distrib_univ f g : (∏ a : α, f a * g a) = (∏ a : α, f a) * (∏ a : α, g a)`.
A product of pointwise products splits into the product of the two products.

**Example.** `(∏ i : Fin 4, f i * g i) = (∏ i : Fin 4, f i) * (∏ i : Fin 4, g i)`.
-/
TheoremDoc NTGame.prod_mul_distrib_univ as "prod_mul_distrib_univ" in "Library"

/--
**Library.** `prod_const_univ c : (∏ _a : α, c) = c ^ Fintype.card α`.
Multiplying a constant `c` once for each element of a finite type `α` gives `c ^ Fintype.card α`.

**Example.** Over `Fin 5`, `(∏ _ : Fin 5, c) = c ^ Fintype.card (Fin 5)`.
-/
TheoremDoc NTGame.prod_const_univ as "prod_const_univ" in "Library"

/--
**Library.** `zmod_card_units p : Fintype.card (ZMod p)ˣ = p - 1` (requiring `[Fact p.Prime]`).
There are `p - 1` nonzero residues modulo a prime `p`.

**Example.** When `p = 7`, `Fintype.card (ZMod 7)ˣ = 6`.
-/
TheoremDoc NTGame.zmod_card_units as "zmod_card_units" in "Library"

/--
**Library.** `units_mul_right_cancel h : a * c = b * c → a = b` in a group of units.
Every unit has an inverse, so a common right factor `c` cancels cleanly.

**Example.** From `x * V = 1 * V` in `(ZMod p)ˣ`, `units_mul_right_cancel` concludes `x = 1`.
-/
TheoremDoc NTGame.units_mul_right_cancel as "units_mul_right_cancel" in "Library"

/--
**Library.** `one_mul x : 1 * x = x`.
Multiplying on the left by `1` leaves any element unchanged.

**Example.** `rw [one_mul]` simplifies `1 * V = V` to `V = V`.
-/
TheoremDoc one_mul as "one_mul" in "Library"

/--
**Library.** `congrArg f h : a = b → f a = f b`.
Applying any function `f` to both sides of an equality preserves equality. Useful for
projecting an equality of units `u = v` down to `(u : ZMod p) = (v : ZMod p)`.

**Example.** From `h : x = y`, `congrArg (fun t => t + 1) h` proves `x + 1 = y + 1`.
-/
TheoremDoc congrArg as "congrArg" in "Library"

/--
**Library.** `units_val_mk0 a ha : ((Units.mk0 a ha : Gˣ) : G) = a`.
Projecting `Units.mk0 a ha` back to the underlying field recovers `a`.

**Example.** `rw [units_val_mk0]` rewrites `↑(Units.mk0 a ha)` to `a`.
-/
TheoremDoc NTGame.units_val_mk0 as "units_val_mk0" in "Library"

/--
**Library.** `units_val_pow u n : ((u ^ n : Mˣ) : M) = (u : M) ^ n`.
Coercion from units to the underlying ring commutes with natural-number powers.

**Example.** `rw [units_val_pow]` rewrites `↑(u ^ 4)` to `(↑u) ^ 4`.
-/
TheoremDoc NTGame.units_val_pow as "units_val_pow" in "Library"

/--
**Library.** `units_val_one : ((1 : Mˣ) : M) = 1`.
The underlying ring element of the identity unit `1` is `1`.

**Example.** `rw [units_val_one]` rewrites `(↑(1 : (ZMod p)ˣ) : ZMod p)` to `1`.
-/
TheoremDoc NTGame.units_val_one as "units_val_one" in "Library"

/-! ### Definitions and Library theorems introduced in W5.4–W5.8 -/

/--
**Multiplicative order (`orderOf u`).** The smallest positive natural number `d` such that
`u ^ d = 1`. For any unit `u : (ZMod p)ˣ` (`p` prime):

* `orderOf_pos_units p u : 0 < orderOf u`
* `pow_orderOf_eq_one_units p u : u ^ orderOf u = 1`
* `orderOf_le_of_pow_eq_one_units p u hn h : 0 < n → u ^ n = 1 → orderOf u ≤ n`

**Example.** In `(ZMod 5)ˣ`, `2¹ = 2`, `2² = 4`, `2³ = 3`, `2⁴ = 1`, so `orderOf (2 : (ZMod 5)ˣ) = 4`.
-/
DefinitionDoc orderOf as "orderOf" in "Clock"

/--
**Modular square root of `-d` (`Root d p`).** Defined as:

    Root d p   means   ∃ r : ZMod p, r ^ 2 = -(d : ZMod p)

In particular, `Root 1 p` means `-1` has a square root modulo `p`, i.e., `∃ r : ZMod p, r ^ 2 = -1`.

**Example.** `Root 1 5` holds with witness `2 : ZMod 5`, because `2 ^ 2 = 4 = -1` in `ZMod 5`.
-/
DefinitionDoc NTGame.Root as "Root" in "Clock"

/--
**Library.** `orderOf_pos_units p u : 0 < orderOf u`.
Every unit `u : (ZMod p)ˣ` (for prime `p`) has positive multiplicative order.

**Example.** `have hd : 0 < orderOf u := orderOf_pos_units p u` gives positivity for division
by `orderOf u`.
-/
TheoremDoc NTGame.orderOf_pos_units as "orderOf_pos_units" in "Library"

/--
**Library.** `pow_orderOf_eq_one_units p u : u ^ orderOf u = 1`.
Raising any unit `u : (ZMod p)ˣ` to its multiplicative order returns `1`.

**Example.** If `h : orderOf u = 4`, then `rw [← h]; exact pow_orderOf_eq_one_units p u` proves `u ^ 4 = 1`.
-/
TheoremDoc NTGame.pow_orderOf_eq_one_units as "pow_orderOf_eq_one_units" in "Library"

/--
**Library.** `orderOf_le_of_pow_eq_one_units p u hn h : orderOf u ≤ n`.
Minimality of multiplicative order: if `0 < n` and `u ^ n = 1`, then `orderOf u ≤ n`.

**Example.** If `u ^ 3 = 1`, then `orderOf_le_of_pow_eq_one_units p u (by omega) h` gives `orderOf u ≤ 3`.
-/
TheoremDoc NTGame.orderOf_le_of_pow_eq_one_units as "orderOf_le_of_pow_eq_one_units" in "Library"

/--
**Library.** `pow_add a m n : a ^ (m + n) = a ^ m * a ^ n`.
Splits a power of a sum into a product of powers (use `← pow_add` to combine).

**Example.** `rw [pow_add]` turns `x ^ (2 + 3)` into `x ^ 2 * x ^ 3`.
-/
TheoremDoc pow_add as "pow_add" in "Library"

/--
**Library.** `pow_mul a m n : a ^ (m * n) = (a ^ m) ^ n`.
Turns a power of a product into an iterated power (use `← pow_mul` in reverse).

**Example.** `rw [pow_mul]` turns `r ^ (2 * 3)` into `(r ^ 2) ^ 3`.
-/
TheoremDoc pow_mul as "pow_mul" in "Library"

/--
**Library.** `one_pow n : (1 : M) ^ n = 1`.
Any natural-number power of `1` is `1`.

**Example.** `rw [one_pow]` simplifies `(1 : (ZMod 7)ˣ) ^ k` to `1`.
-/
TheoremDoc one_pow as "one_pow" in "Library"

/--
**Library.** `mul_one x : x * 1 = x`.
Multiplying on the right by `1` leaves any element unchanged.

**Example.** `rw [mul_one]` simplifies `u ^ r * 1 = 1` to `u ^ r = 1`.
-/
TheoremDoc mul_one as "mul_one" in "Library"

/--
**Library.** `mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0` (in a field or integral domain).
A product in `ZMod p` (for prime `p`) vanishes iff one of its factors vanishes.

**Example.** From `h : (x - 2) * (x - 3) = 0` in `ZMod 7`, `mul_eq_zero.mp h` gives
`x - 2 = 0 ∨ x - 3 = 0`.
-/
TheoremDoc mul_eq_zero as "mul_eq_zero" in "Library"

/--
**Library.** `sub_eq_zero : a - b = 0 ↔ a = b`.
A difference is zero iff the two terms are equal.

**Example.** From `h : x - 3 = 0`, `sub_eq_zero.mp h` proves `x = 3`.
-/
TheoremDoc sub_eq_zero as "sub_eq_zero" in "Library"

/--
**Library.** `eq_neg_of_add_eq_zero_left h : a + b = 0 → a = -b`.
Moving `b` to the right side of `a + b = 0` negates it.

**Example.** From `h : x + 4 = 0`, `eq_neg_of_add_eq_zero_left h` proves `x = -4`.
-/
TheoremDoc eq_neg_of_add_eq_zero_left as "eq_neg_of_add_eq_zero_left" in "Library"

/--
**Library.** `Fact.out : P` whenever `[Fact P]` is in the context.
Extracts an ordinary hypothesis (such as `p.Prime`) from a square-bracket typeclass instance
`[Fact p.Prime]`.

**Example.** Inside a theorem with `[Fact p.Prime]`, `have hp : p.Prime := Fact.out` recovers
`hp : p.Prime`.
-/
TheoremDoc Fact.out as "Fact.out" in "Library"

/--
**Library.** `prime_odd_of_ne_two p hp hp2 : p % 2 = 1`.
Every prime number other than `2` is odd.

**Example.** For `p = 7`, `prime_odd_of_ne_two 7 hp (by omega)` gives `7 % 2 = 1`.
-/
TheoremDoc NTGame.prime_odd_of_ne_two as "prime_odd_of_ne_two" in "Library"

/--
**Library.** `neg_one_pow_odd k : (-1 : R) ^ (2 * k + 1) = -1`.
Any odd power of `-1` in a ring equals `-1`.

**Example.** `neg_one_pow_odd 3` proves `(-1 : ZMod 11) ^ (2 * 3 + 1) = -1`.
-/
TheoremDoc NTGame.neg_one_pow_odd as "neg_one_pow_odd" in "Library"

/--
**Library.** `two_ne_zero_zmod p hp2 : (2 : ZMod p) ≠ 0` (for `[Fact p.Prime]` and `p ≠ 2`).
In `ZMod p` for an odd prime `p`, `2` is nonzero — so `1 ≠ -1`.

**Example.** If you deduce `(2 : ZMod p) = 0` for an odd prime `p`, `exact two_ne_zero_zmod p hp2 h`
derives `False`.
-/
TheoremDoc NTGame.two_ne_zero_zmod as "two_ne_zero_zmod" in "Library"

/--
**Library.** `one_ne_zero : (1 : R) ≠ 0` (in any nontrivial ring, such as `ZMod p` for prime `p`).
`1` is not equal to `0`.

**Example.** From `h : (1 : ZMod p) = 0`, `exact one_ne_zero h` closes a `False` goal.
-/
TheoremDoc one_ne_zero as "one_ne_zero" in "Library"

/--
**Library (cyclicity of finite-field units).** `exists_primitive_root p : ∃ g : (ZMod p)ˣ, orderOf g = p - 1`.
For any prime `p`, the unit group `(ZMod p)ˣ` is cyclic: there exists at least one generator
(primitive root) `g` whose multiplicative order is `p - 1`. Note that *some* unit has order
`p - 1`, not *every* unit (for instance `1` always has order `1`).

**Example.** In `(ZMod 7)ˣ`, `3` has order `6` (a generator), whereas `2` only has order `3`.
-/
TheoremDoc NTGame.exists_primitive_root as "exists_primitive_root" in "Library"

/--
**Library.** `Nat.dvd_antisymm h1 h2 : a ∣ b → b ∣ a → a = b`.
On natural numbers, mutual divisibility implies equality.

**Example.** From `h1 : d ∣ 6` and `h2 : 6 ∣ d`, `Nat.dvd_antisymm h1 h2` proves `d = 6`.
-/
TheoremDoc Nat.dvd_antisymm as "Nat.dvd_antisymm" in "Library"

/--
**Library.** `Nat.mul_left_cancel ht h : 0 < t → t * a = t * b → a = b`.
Cancelling a positive left factor in a natural-number multiplication equality.

**Example.** From `ht : 0 < 5` and `h : 5 * x = 5 * y`, `Nat.mul_left_cancel ht h` proves `x = y`.
-/
TheoremDoc Nat.mul_left_cancel as "Nat.mul_left_cancel" in "Library"

/--
**Library.** `units_ext h : (u : M) = (v : M) → u = v`.
Two units with equal underlying ring values are equal as units.

**Example.** From `h : ((u ^ 2 : (ZMod p)ˣ) : ZMod p) = ((1 : (ZMod p)ˣ) : ZMod p)`,
`units_ext h` proves `u ^ 2 = 1` in `(ZMod p)ˣ`.
-/
TheoremDoc NTGame.units_ext as "units_ext" in "Library"
