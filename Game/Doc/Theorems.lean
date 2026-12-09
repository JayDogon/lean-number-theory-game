import GameApi

/-! Theorem cards for results proved in the game appear next to the level that proves
them (`TheoremDoc` in the level file); library cards live here, labelled **Library**. -/

/--
**Library.** `Nat.mul_comm a b : a * b = b * a`: multiplication of natural numbers is
commutative. Use it with `rw [Nat.mul_comm]` (rewrites the first product it finds) or
`rw [Nat.mul_comm a b]` to say which one.

**Example.** Goal `3 * x = x * 3` is closed by `rw [Nat.mul_comm]`.
-/
TheoremDoc Nat.mul_comm as "Nat.mul_comm" in "Library"

/--
**Library.** `Nat.mul_assoc a b c : a * b * c = a * (b * c)`: regrouping a product.
`a * b * c` means `(a * b) * c`.

**Example.** Goal `2 * (3 * x) = 2 * 3 * x` is closed by `rw [Nat.mul_assoc]`.
-/
TheoremDoc Nat.mul_assoc as "Nat.mul_assoc" in "Library"

/--
**Library.** `Eq.symm h : b = a` from `h : a = b`: the same equation read from right to left
(also written `h.symm`). Reach for it whenever a card or a goal wants an equation the other
way round; `rw [h.symm]` does the same as `rw [← h]`.

**Example.** With `hk : 1 = u * k`, both `hk.symm` and `Eq.symm hk` are proofs of
`u * k = 1`; `exact Eq.symm hk` closes the goal `u * k = 1`.
-/
TheoremDoc Eq.symm as "Eq.symm" in "Library"

/--
**Library.** `Eq.trans h k : a = c` from `h : a = b` and `k : b = c`: two equations whose
middle terms agree compose into one (also written `h.trans k`). It builds the proof directly
from your hypotheses, where `rw` changes the goal one step at a time.

**Example.** With `h : x = y` and `k : y = 3`, `exact Eq.trans h k` (or `exact h.trans k`)
closes the goal `x = 3`.
-/
TheoremDoc Eq.trans as "Eq.trans" in "Library"
