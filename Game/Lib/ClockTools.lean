import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-! # `NTGame.Lib.ClockTools`: modular arithmetic, unit groups, orders, and cyclicity.

Support module for W5 (`Clock`) and its downstream worlds (W6, W8, W9). Every theorem here
is a *Library* card matching the contract in `design-2026-12-07.md`:
* equality in `ZMod m` ↔ integer congruence ↔ divisibility of difference, plus zero-cast cards;
* unit coercion / `Units.mk0` / unit group cardinality `p - 1`;
* `orderOf` minimal-positive-exponent interface (NOT `orderOf_dvd_of_pow_eq_one`);
* parity and nonzero-2 facts for odd primes;
* finite-field unit-group cyclicity (`∃ g : (ZMod p)ˣ, orderOf g = p - 1`), NOT a
  prepackaged square-root-of-`-1` classification or FLT theorem.
-/

namespace NTGame

/-- `Root d p` means `-d` has a square root modulo `p`, i.e., `∃ r : ZMod p, r ^ 2 = -(d : ZMod p)`. -/
def Root (d : ℤ) (p : ℕ) : Prop := ∃ r : ZMod p, r ^ 2 = -(d : ZMod p)

/-! ### Equality, congruence, and divisibility in `ZMod m` -/

/-- Two integer casts are equal in `ZMod m` iff they are congruent modulo `m`. -/
theorem zmod_intCast_eq_iff_modEq (a b : ℤ) (m : ℕ) :
    (a : ZMod m) = (b : ZMod m) ↔ a ≡ b [ZMOD (m : ℤ)] :=
  ZMod.intCast_eq_intCast_iff a b m

/-- Integer congruence `a ≡ b [ZMOD n]` means `n ∣ b - a`. -/
theorem int_modEq_iff_dvd (a b n : ℤ) :
    a ≡ b [ZMOD n] ↔ n ∣ b - a :=
  Int.modEq_iff_dvd

/-- An integer casts to `0` in `ZMod m` iff `(m : ℤ) ∣ a`. -/
theorem zmod_intCast_eq_zero_iff_dvd (a : ℤ) (m : ℕ) :
    (a : ZMod m) = 0 ↔ (m : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a m

/-- A natural number casts to `0` in `ZMod m` iff `m ∣ a`. -/
theorem zmod_natCast_eq_zero_iff_dvd (a m : ℕ) :
    (a : ZMod m) = 0 ↔ m ∣ a :=
  ZMod.natCast_eq_zero_iff a m

/-! ### Units of `ZMod p` -/

/-- The number of units in `ZMod p` for a prime `p` is `p - 1`. -/
theorem zmod_card_units (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p)ˣ = p - 1 :=
  ZMod.card_units p

/-- `u⁻¹ * (u * v) = v` in any group of units. -/
theorem units_inv_mul_cancel_left {M : Type*} [Monoid M] (u v : Mˣ) :
    u⁻¹ * (u * v) = v :=
  inv_mul_cancel_left u v

/-- `u * (u⁻¹ * v) = v` in any group of units. -/
theorem units_mul_inv_cancel_left {M : Type*} [Monoid M] (u v : Mˣ) :
    u * (u⁻¹ * v) = v :=
  mul_inv_cancel_left u v

/-- Cancelling a common right factor in a group of units. -/
theorem units_mul_right_cancel {M : Type*} [Monoid M] {a b c : Mˣ} (h : a * c = b * c) :
    a = b :=
  mul_right_cancel h

/-- Two units with the same underlying value are equal. -/
theorem units_ext {M : Type*} [Monoid M] {u v : Mˣ} (h : (u : M) = (v : M)) : u = v :=
  Units.ext h

/-- The underlying value of `Units.mk0 a ha` is `a`. -/
theorem units_val_mk0 {G : Type*} [GroupWithZero G] (a : G) (ha : a ≠ 0) :
    ((Units.mk0 a ha : Gˣ) : G) = a :=
  Units.val_mk0 ha

/-- Coercing a unit power is the power of the coerced unit. -/
theorem units_val_pow {M : Type*} [Monoid M] (u : Mˣ) (n : ℕ) :
    ((u ^ n : Mˣ) : M) = (u : M) ^ n :=
  Units.val_pow_eq_pow_val u n

/-- Coercing the identity unit `1` gives `1`. -/
theorem units_val_one {M : Type*} [Monoid M] :
    ((1 : Mˣ) : M) = 1 :=
  Units.val_one

/-! ### Multiplicative order (minimal positive exponent interface) -/

/-- Every unit of `ZMod p` (`p` prime) has positive multiplicative order. -/
theorem orderOf_pos_units (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    0 < orderOf u :=
  orderOf_pos u

/-- Raising a unit to its multiplicative order gives `1`. -/
theorem pow_orderOf_eq_one_units (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    u ^ orderOf u = 1 :=
  pow_orderOf_eq_one u

/-- Minimality: if `0 < n` and `u ^ n = 1`, then `orderOf u ≤ n`. -/
theorem orderOf_le_of_pow_eq_one_units (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ)
    {n : ℕ} (hn : 0 < n) (h : u ^ n = 1) :
    orderOf u ≤ n :=
  orderOf_le_of_pow_eq_one hn h

/-! ### Odd primes and sign powers -/

/-- Every prime other than `2` is odd (`p % 2 = 1`). -/
theorem prime_odd_of_ne_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hp2
  · exact hodd

/-- An odd power of `-1` is `-1`. -/
theorem neg_one_pow_odd {R : Type*} [Ring R] (k : ℕ) : (-1 : R) ^ (2 * k + 1) = -1 := by
  rw [pow_add, pow_mul, pow_one, neg_one_sq, one_pow, one_mul]

/-- For an odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have h2le : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp2 (le_antisymm hle h2le)

/-! ### Cyclicity of `(ZMod p)ˣ` (labelled Library premise) -/

/-- **Library (cyclicity of finite-field units).** For prime `p`, the unit group `(ZMod p)ˣ`
has a generator `g` of order `p - 1`. -/
theorem exists_primitive_root (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [hg, Nat.card_eq_fintype_card, ZMod.card_units]

end NTGame
