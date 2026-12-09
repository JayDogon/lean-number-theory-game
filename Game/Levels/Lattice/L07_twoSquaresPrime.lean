import Game.Levels.Lattice.L06_twoSquaresFromRoot

World "Lattice"
Level 7
Title "Boss: Fermat's two-squares theorem"

Introduction "
Assemble the two halves you earned in **The modular clock**, **The right triangle
workshop**, and **One collision, two squares** to classify every prime representable as a
sum of two integer squares:

    Rep 1 p ↔ p = 2 ∨ p % 4 = 1

Both parent worlds contribute one direction:

* **Necessity (`→`):** If `a ^ 2 + b ^ 2 = p` and `p ≠ 2`, then `p` is odd, so `p % 4` is
  `1` or `3`. Which result from World 7 eliminates `3`?
* **Sufficiency (`←`):** Which result from World 5 supplies a modular root of `-1` when
  `p = 2` or `p % 4 = 1`, and which level in this world turns that root into `Rep 1 p`?

No new cards are needed — your toolbox is complete.
"

/-- **Fermat's two-squares theorem:** a prime `p` is `a ^ 2 + b ^ 2` over `ℤ` iff
`p = 2` or `p % 4 = 1`. -/
TheoremDoc NTGame.twoSquaresPrime as "twoSquaresPrime" in "Proved here"

namespace NTGame

/-- A prime `p` is a sum of two integer squares if and only if `p = 2` or `p % 4 = 1`. -/
Statement twoSquaresPrime (p : ℕ) (hp : p.Prime) : Rep 1 p ↔ p = 2 ∨ p % 4 = 1 := by
  Hint "Split the equivalence `↔` with `constructor`."
  constructor
  · Hint "Necessity: assume `hrep : Rep 1 {p}`, unpack `⟨a, b, hab⟩`, unfold `Q`, and split
    on `by_cases hp2 : {p} = 2`. In the odd branch, combine `prime_odd_of_ne_two` and
    `squaresAtFour a b`."
    Hint (hidden := true) "
    intro hrep
    obtain ⟨a, b, hab⟩ := hrep
    unfold Q at hab
    by_cases hp2 : {p} = 2
    · left
      exact hp2
    · right
      have hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} {hp} hp2
      obtain ⟨_, hne3⟩ := squaresAtFour a b
      have hsum : a ^ 2 + b ^ 2 = ({p} : ℤ) := by linarith
      rw [hsum] at hne3
      omega"
    intro hrep
    obtain ⟨a, b, hab⟩ := hrep
    unfold Q at hab
    by_cases hp2 : p = 2
    · left
      exact hp2
    · right
      have hodd : p % 2 = 1 := prime_odd_of_ne_two p hp hp2
      obtain ⟨_, hne3⟩ := squaresAtFour a b
      have hsum : a ^ 2 + b ^ 2 = (p : ℤ) := by linarith
      rw [hsum] at hne3
      omega
  · Hint "Sufficiency: use `minusOneClock {p} {hp}` from World 5 to get `Root 1 {p}`, then
    apply `twoSquaresFromRoot {p} {hp}` (or handle `{p} = 2` directly with witnesses `(1, 1)`)."
    Hint (hidden := true) "
    intro h
    have hroot : Root 1 {p} := Iff.mpr (minusOneClock {p} {hp}) h
    exact twoSquaresFromRoot {p} {hp} hroot"
    intro h
    Branch
      rcases h with hp2 | h1
      · refine ⟨1, 1, ?_⟩
        unfold Q
        rw [hp2]
        norm_num
      · exact twoSquaresFromRoot p hp (Iff.mpr (minusOneClock p hp) (Or.inr h1))
    have hroot : Root 1 p := Iff.mpr (minusOneClock p hp) h
    exact twoSquaresFromRoot p hp hroot

end NTGame


Conclusion "
**World complete.** You have proved **Fermat's two-squares theorem** from one finite-box
collision:

    twoSquaresPrime (p : ℕ) (hp : p.Prime) : Rep 1 p ↔ p = 2 ∨ p % 4 = 1

A few immediate consequences worth keeping in mind:

* At `p = 2`, the explicit representation is `Q 1 1 1 = 1 ^ 2 + 1 ^ 2 = 2`.
* **Odd-prime corollary:** for any prime `p ≠ 2`, `Rep 1 p ↔ p % 4 = 1`.
* **Natural-coordinate variant:** if `a, b : ℤ` satisfy `a ^ 2 + b ^ 2 = (p : ℤ)`, then
  `(a.natAbs) ^ 2 + (b.natAbs) ^ 2 = p` in `ℕ` (the integer target domain stays clean for
  general forms `Q d a b` without losing sign information).

In the final world, **Cox's two doors**, you will reuse `smallMultiple` unchanged to
classify primes of the form `x ^ 2 + 2 * y ^ 2` and `x ^ 2 + 3 * y ^ 2`!
"
