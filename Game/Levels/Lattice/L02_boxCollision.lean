import Game.Levels.Lattice.L01_primeBetweenSquares

World "Lattice"
Level 2
Title "Two points, one residue"

Introduction "
We now place Thue's box on screen. (The world introduction shows the box for `p = 13`,
`r = 5`: sixteen points `(i, j)` with `0 ≤ i, j ≤ 3`, thirteen possible keys, and the
collision `(3, 0)`, `(0, 2)` with key `3`.)

* `Fin n` is the finite type `{0, 1, …, n - 1}` of size `n`; each `i : Fin n` carries its
  natural value `i.val : ℕ` and its bound `i.isLt : i.val < n`.
* `Box s` is an abbreviation for the Cartesian product `Fin (s + 1) × Fin (s + 1)`: the
  `(s + 1) × (s + 1)` grid `{0, …, s} × {0, …, s}`, **including** the corner `(s, s)`.
* For `r : ZMod p` and `U : Box s`, the collision key is

      key p r U := ((U.1.val : ℕ) : ZMod p) - r * ((U.2.val : ℕ) : ZMod p)

Notice the hypothesis `[Fact p.Prime]` in the signature: Lean uses this typeclass instance
automatically to know `ZMod p` is a finite type of size `p` (`card_zmod_eq`). Whenever you
need the ordinary proposition `p.Prime` (for `primeBetweenSquares`), call `fact_prime p`.

Your **Library** cards for counting and pigeonhole are:
* `card_zmod_eq p : Fintype.card (ZMod p) = p`
* `card_prod_eq α β : Fintype.card (α × β) = Fintype.card α * Fintype.card β`
* `card_fin_eq n : Fintype.card (Fin n) = n`
* `pigeonhole_card_lt f h : Fintype.card β < Fintype.card α → ∃ x y, x ≠ y ∧ f x = f y`

Note: classical finite pigeonhole proves *existence* of a colliding pair `U ≠ V`; it does
not return a runnable algorithm to compute which pair collided.
"

/-- For prime `p` and `r : ZMod p`, two distinct points in `Box (Nat.sqrt p)` share the same `key p r`. -/
TheoremDoc NTGame.boxCollision as "boxCollision" in "Proved here"

namespace NTGame

/-- Pigeonhole on `Box (Nat.sqrt p) → ZMod p`: two distinct grid points collide under `key p r`. -/
Statement boxCollision (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    ∃ U V : Box (Nat.sqrt p), U ≠ V ∧ key p r U = key p r V := by
  Hint "Count pairs, not coordinates; the corner `(s, s)` belongs to the board. First prove
  `have hcard : Fintype.card (ZMod {p}) < Fintype.card (Box (Nat.sqrt {p})) := by ...`,
  then apply `pigeonhole_card_lt (key {p} {r})`."
  Hint (hidden := true) "The domain is `Fin (s + 1) × Fin (s + 1)`. Rewrite its cardinal and
  use the *upper* inequality from `primeBetweenSquares`:
  ```lean
  have hcard : Fintype.card (ZMod {p}) < Fintype.card (Box (Nat.sqrt {p})) := by
    unfold Box
    rw [card_zmod_eq, card_prod_eq, card_fin_eq]
    obtain ⟨_, hup⟩ := primeBetweenSquares {p} (fact_prime {p})
    have hsq : (Nat.sqrt {p} + 1) ^ 2 = (Nat.sqrt {p} + 1) * (Nat.sqrt {p} + 1) := by ring
    omega
  exact pigeonhole_card_lt (key {p} {r}) hcard
  ```"
  have hcard : Fintype.card (ZMod p) < Fintype.card (Box (Nat.sqrt p)) := by
    Hint "The domain is `Fin (Nat.sqrt {p} + 1) × Fin (Nat.sqrt {p} + 1)`. Unfold `Box`,
    rewrite its cardinal with `card_zmod_eq`, `card_prod_eq`, `card_fin_eq`, and use the
    *upper* inequality from `primeBetweenSquares {p} (fact_prime {p})`."
    unfold Box
    rw [card_zmod_eq, card_prod_eq, card_fin_eq]
    obtain ⟨_, hup⟩ := primeBetweenSquares p (fact_prime p)
    have hsq : (Nat.sqrt p + 1) ^ 2 = (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := by ring
    omega
  Hint "Apply `pigeonhole_card_lt (key {p} {r}) {hcard}`."
  exact pigeonhole_card_lt (key p r) hcard

end NTGame


Conclusion "
One cardinal comparison — `p < (s + 1) ^ 2` — forced a collision `U ≠ V` with
`key p r U = key p r V`.

Notice how clean that was: no `Finset.image`, no double sums, no choice of representatives.
Next you will subtract the coordinates of `U` and `V` in `ℤ` to extract a nonzero short
integer vector `(a, b)` with `(a : ZMod p) = r * (b : ZMod p)`.
"

NewDefinition Fin Prod NTGame.Box NTGame.key Fintype.card
NewTheorem NTGame.fact_prime NTGame.card_fin_eq NTGame.card_prod_eq NTGame.card_zmod_eq
  NTGame.pigeonhole_card_lt
