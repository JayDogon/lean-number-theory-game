import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # `NTGame.Lib.FiniteTools`: generic finite-type product identities.

Support module, proof-checked, imported by worlds that reindex or split finite products
(starting at W5 `Clock`). Every fact here is a *Library* card: generic over arbitrary
`Fintype` / `CommMonoid` types, never specialized to a level's conclusion.

Integration note (W4/W5/W8 coordination): this file currently provides the W5 finite-product
cards; Fable will merge W4's finite natural set upper-bound card and W8's `Fintype.card` /
pigeonhole cards into this shared module.
-/

open scoped BigOperators

namespace NTGame

/-- Reindex a product over a finite type along a bijection `e : α ≃ β`. -/
theorem prod_reindex_equiv {α β M : Type*} [Fintype α] [Fintype β] [CommMonoid M]
    (e : α ≃ β) (f : β → M) :
    (∏ a : α, f (e a)) = ∏ b : β, f b :=
  Fintype.prod_equiv e (fun a => f (e a)) f (fun _ => rfl)

/-- A product of pointwise products splits into the product of the two products. -/
theorem prod_mul_distrib_univ {α M : Type*} [Fintype α] [CommMonoid M] (f g : α → M) :
    (∏ a : α, f a * g a) = (∏ a : α, f a) * (∏ a : α, g a) :=
  Finset.prod_mul_distrib

/-- The product of a constant `c` over a finite type `α` is `c ^ Fintype.card α`. -/
theorem prod_const_univ {α M : Type*} [Fintype α] [CommMonoid M] (c : M) :
    (∏ _a : α, c) = c ^ Fintype.card α := by
  simp [Finset.prod_const]

end NTGame
