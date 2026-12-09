import Game.Levels.Clock.L01_sameClock
import Game.Lib.FiniteTools

open scoped BigOperators

World "Clock"
Level 2
Title "Shuffling the nonzero hours"

Introduction "
When `p` is prime, the nonzero residues modulo `p` form a finite group `(ZMod p)ˣ` under
multiplication — the **units** of `ZMod p`. Notice the hypothesis `[Fact p.Prime]` in square
brackets: Lean uses square-bracket parameters as *evidence found automatically* (a typeclass
instance) when the statement itself needs `ZMod p` to be a finite field or `(ZMod p)ˣ` to be
a `Fintype`. Later, when a theorem takes an ordinary `hp : p.Prime`, you can promote it
locally with `letI : Fact p.Prime := ⟨hp⟩`.

In this level the notation `∏ v : (ZMod p)ˣ, f v` (enabled by `open scoped BigOperators`)
means the product over all `v` in `Finset.univ : Finset (ZMod p)ˣ`. By convention, a product
over an empty finite type is `1`.

Multiplying every unit `v` by a fixed unit `u` merely **permutes** `(ZMod p)ˣ`, so the
product of all `u * v` equals the product of all `v`. Working inside `(ZMod p)ˣ` guarantees
every factor has an inverse `u⁻¹`, with cancellation cards:

* `units_inv_mul_cancel_left u v : u⁻¹ * (u * v) = v`
* `units_mul_inv_cancel_left u v : u * (u⁻¹ * v) = v`

A bijection between types `α` and `β` is written `α ≃ β` and built with
`Equiv.mk toFun invFun left_inv right_inv`. For example, swapping coordinates on `ℕ × ℕ` is
`Equiv.mk (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)`.

Your **Library** card `prod_reindex_equiv e f` says that reindexing any finite product along
any bijection `e : α ≃ β` preserves its value: `(∏ a : α, f (e a)) = ∏ b : β, f b`.

Build the left-multiplication bijection on `(ZMod p)ˣ` and apply `prod_reindex_equiv`.
"

/-- Multiplying all units of `ZMod p` by a fixed unit `u` leaves their product unchanged. -/
TheoremDoc NTGame.moveUnits as "moveUnits" in "Proved here"

namespace NTGame

/-- Left-multiplication by a unit `u : (ZMod p)ˣ` permutes the units, preserving their product. -/
Statement moveUnits (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    (∏ v : (ZMod p)ˣ, u * v) = ∏ v : (ZMod p)ˣ, v := by
  Hint "First define the permutation `e : (ZMod p)ˣ ≃ (ZMod p)ˣ` sending `v ↦ {u} * v` with
  inverse `v ↦ {u}⁻¹ * v`, using `let e : (ZMod {p})ˣ ≃ (ZMod {p})ˣ := Equiv.mk …`."
  Hint (hidden := true) "Build `e` with:
  ```lean
  let e : (ZMod {p})ˣ ≃ (ZMod {p})ˣ :=
    Equiv.mk (fun v => {u} * v) (fun v => {u}⁻¹ * v)
      (fun v => units_inv_mul_cancel_left {u} v)
      (fun v => units_mul_inv_cancel_left {u} v)
  ```"
  let e : (ZMod p)ˣ ≃ (ZMod p)ˣ :=
    Equiv.mk (fun v => u * v) (fun v => u⁻¹ * v)
      (fun v => units_inv_mul_cancel_left u v)
      (fun v => units_mul_inv_cancel_left u v)
  Hint "Now apply `prod_reindex_equiv` to your bijection `e` and the identity function
  `fun v => v`."
  Hint (hidden := true) "Type `exact prod_reindex_equiv e (fun v => v)`."
  exact prod_reindex_equiv e (fun v => v)

end NTGame

Conclusion "
Because `u` is a unit, left-multiplication `v ↦ u * v` has the explicit two-sided inverse
`v ↦ u⁻¹ * v`, so it is a bijection of `(ZMod p)ˣ` onto itself. Reindexing the product over
all units leaves the total unchanged.

In the next level, distributing `u` out of the left-hand product turns this single
permutation identity into Fermat's Little Theorem.
"

NewTactic «letI» ext
NewDefinition Fact Units Equiv Equiv.mk
NewTheorem NTGame.prod_reindex_equiv NTGame.units_inv_mul_cancel_left
  NTGame.units_mul_inv_cancel_left
