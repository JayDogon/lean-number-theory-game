import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # `NTGame.Lib.BoxTools`: Thue box, collision key, finite-cardinal and coordinate cards.

Support module for W8 (`Lattice`) and downstream W9 (`Cox`). Defines `NTGame.Box` and
`NTGame.key`, plus small generic Library cards for `Nat.sqrt`, `Fintype.card`, finite
pigeonhole, and `Fin (s + 1)` coordinate differences. None of the cards here solves a
level's conclusion (`primeBetweenSquares`, `boxCollision`, `shortVector`, `rootDividesNorm`,
`smallMultiple`, or two-squares classification).
-/

namespace NTGame

/-- The `(s + 1) × (s + 1)` integer grid `{0, …, s} × {0, …, s}` used in Thue's box argument. -/
abbrev Box (s : ℕ) := Fin (s + 1) × Fin (s + 1)

/-- Residue-class key `(i, j) ↦ i - r * j` in `ZMod p` for a box coordinate `U : Box s`. -/
def key (p : ℕ) {s : ℕ} (r : ZMod p) (U : Box s) : ZMod p :=
  ((U.1.val : ℕ) : ZMod p) - r * ((U.2.val : ℕ) : ZMod p)

/-! ### Floor-square-root and prime-divisor cards (W8.1) -/

/-- The square of `Nat.sqrt n` is at most `n`. -/
theorem nat_sqrt_sq_le (n : ℕ) : (Nat.sqrt n) ^ 2 ≤ n :=
  Nat.sqrt_le' n

/-- Every natural `n` is strictly less than `(Nat.sqrt n + 1) ^ 2`. -/
theorem nat_lt_succ_sqrt_sq (n : ℕ) : n < (Nat.sqrt n + 1) ^ 2 :=
  Nat.lt_succ_sqrt' n

/-- For `1 < n`, `Nat.sqrt n` is strictly smaller than `n`. -/
theorem nat_sqrt_lt_self (n : ℕ) (hn : 1 < n) : Nat.sqrt n < n :=
  Nat.sqrt_lt_self hn

/-- Every prime number satisfies `1 < p`. -/
theorem prime_one_lt (p : ℕ) (hp : p.Prime) : 1 < p :=
  hp.one_lt

/-- The only natural divisors of a prime `p` are `1` and `p`. -/
theorem prime_dvd_eq_one_or_self (p d : ℕ) (hp : p.Prime) (hd : d ∣ p) : d = 1 ∨ d = p :=
  (Nat.dvd_prime hp).mp hd

/-! ### Finite-type cardinality and pigeonhole cards (W8.2) -/

/-- Extract `p.Prime` from the typeclass instance `[Fact p.Prime]`. -/
theorem fact_prime (p : ℕ) [Fact p.Prime] : p.Prime :=
  Fact.out

/-- The finite type `Fin n` has cardinality `n`. -/
theorem card_fin_eq (n : ℕ) : Fintype.card (Fin n) = n :=
  Fintype.card_fin n

/-- The cardinality of a product of finite types is the product of their cardinalities. -/
theorem card_prod_eq (α β : Type*) [Fintype α] [Fintype β] :
    Fintype.card (α × β) = Fintype.card α * Fintype.card β :=
  Fintype.card_prod α β

/-- For any positive modulus `p` (`[NeZero p]`), `ZMod p` has cardinality `p`. -/
theorem card_zmod_eq (p : ℕ) [NeZero p] : Fintype.card (ZMod p) = p :=
  ZMod.card p

/-- **Finite pigeonhole:** if `Fintype.card β < Fintype.card α`, any map `f : α → β` has a
collision `x ≠ y` with `f x = f y`. -/
theorem pigeonhole_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (h : Fintype.card β < Fintype.card α) :
    ∃ x y : α, x ≠ y ∧ f x = f y :=
  Fintype.exists_ne_map_eq_of_card_lt f h

/-! ### Coordinate bounds and differences on `Fin (s + 1)` (W8.3) -/

/-- The signed difference of two coordinates in `Fin (s + 1)` has absolute value at most `s`. -/
theorem fin_diff_abs_le {s : ℕ} (i j : Fin (s + 1)) :
    |(i.val : ℤ) - (j.val : ℤ)| ≤ (s : ℤ) := by
  have hi : i.val < s + 1 := i.isLt
  have hj : j.val < s + 1 := j.isLt
  rw [abs_le]
  constructor <;> omega

/-- Two elements of `Fin n` whose integer-cast values have difference `0` are equal. -/
theorem fin_eq_of_intCast_sub_eq_zero {n : ℕ} {i j : Fin n}
    (h : (i.val : ℤ) - (j.val : ℤ) = 0) : i = j :=
  Fin.ext (by omega)

/-- Two pairs are equal if their first and second components are equal. -/
theorem prod_eq_of_components {α β : Type*} {U V : α × β}
    (h1 : U.1 = V.1) (h2 : U.2 = V.2) : U = V :=
  Prod.ext h1 h2

/-- Casting a signed difference of two naturals into `ZMod p` gives the difference of their casts. -/
theorem zmod_cast_sub_eq (p : ℕ) (x y : ℕ) :
    (((x : ℤ) - (y : ℤ) : ℤ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  push_cast
  rfl

/-! ### Order and cast helpers for bounding the norm multiple (W8.5) -/

/-- Casting preserves strict inequality from `ℕ` to `ℤ`. -/
theorem natCast_lt_natCast {a b : ℕ} (h : a < b) : (a : ℤ) < (b : ℤ) :=
  Int.ofNat_lt.mpr h

/-- Multiplying a strict inequality on `ℤ` on the left by a positive integer preserves `<`. -/
theorem mul_lt_mul_of_pos_left' (c x y : ℤ) (hc : 0 < c) (h : x < y) : c * x < c * y :=
  mul_lt_mul_of_pos_left h hc

end NTGame
