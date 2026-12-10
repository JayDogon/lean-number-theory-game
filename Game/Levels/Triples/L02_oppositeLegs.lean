import Game.Levels.Triples.L01_squaresAtFour

World "Triples"
Level 2
Title "Legs of opposite parity"

Introduction "
A **primitive Pythagorean triple** is a triple of natural numbers `(x, y, z)` satisfying

    T x y z   means   x ^ 2 + y ^ 2 = z ^ 2 ∧ x.Coprime y

For example, `(3, 4, 5)` and `(4, 3, 5)` satisfy `T`, whereas `(6, 8, 10)` does not because
`Nat.gcd 6 8 = 2`.

In this level you prove that the legs of a primitive triple always have **opposite parity**
and the hypotenuse is **odd**:

    x % 2 ≠ y % 2 ∧ z % 2 = 1

Why can't `x` and `y` have the same parity?

* **Both even:** `dvd_two_of_mod_two_eq_zero` gives `2 ∣ x` and `2 ∣ y`, so `gcdTest` gives
  `2 ∣ Nat.gcd x y = 1`, contradicting `natUnit`.
* **Both odd:** `odd_sq_mod_four` gives `x ^ 2 % 4 = 1` and `y ^ 2 % 4 = 1`, so
  `z ^ 2 % 4 = (x ^ 2 + y ^ 2) % 4 = 2`. Translate `z ^ 2 % 4` to `ℤ` using
  `natCast_sq_emod_four` and contradict `squaresAtFour`.

Once `x % 2 ≠ y % 2`, squaring preserves parity (`nat_sq_mod_two`), so reducing
`x ^ 2 + y ^ 2 = z ^ 2` modulo `2` forces `z % 2 = 1`.
"

/-- In any primitive triple `T x y z`, the legs have opposite parity and `z` is odd. -/
TheoremDoc NTGame.oppositeLegs as "oppositeLegs" in "Proved here"

namespace NTGame

/-- The legs of a primitive Pythagorean triple have opposite parity, and the hypotenuse is odd. -/
Statement oppositeLegs (x y z : ℕ) (h : T x y z) : x % 2 ≠ y % 2 ∧ z % 2 = 1 := by
  Hint "Unpack `{h} : T {x} {y} {z}` into the equation and coprimality:
  `obtain ⟨hsq, hcop⟩ := {h}`."
  obtain ⟨hsq, hcop⟩ := h
  Hint "Prove `hpar : {x} % 2 ≠ {y} % 2` first by assuming `heq : {x} % 2 = {y} % 2` and
  splitting on `nat_mod_two_cases {x}`."
  have hpar : x % 2 ≠ y % 2 := by
    intro heq
    rcases nat_mod_two_cases x with hx | hx
    · Hint "Both `{x}` and `{y}` are even. Use `dvd_two_of_mod_two_eq_zero`, `gcdTest`, and
      `natUnit` to contradict `{hcop}`."
      Hint (hidden := true) "
      have hy : {y} % 2 = 0 := by omega
      have h2x : 2 ∣ {x} := dvd_two_of_mod_two_eq_zero {x} {hx}
      have h2y : 2 ∣ {y} := dvd_two_of_mod_two_eq_zero {y} hy
      have h2g : 2 ∣ Nat.gcd {x} {y} := (gcdTest 2 {x} {y}).mpr ⟨h2x, h2y⟩
      rw [{hcop}] at h2g
      have h21 : 2 = 1 := (natUnit 2).mp h2g
      omega"
      have hy : y % 2 = 0 := by omega
      have h2x : 2 ∣ x := dvd_two_of_mod_two_eq_zero x hx
      have h2y : 2 ∣ y := dvd_two_of_mod_two_eq_zero y hy
      have h2g : 2 ∣ Nat.gcd x y := (gcdTest 2 x y).mpr ⟨h2x, h2y⟩
      rw [hcop] at h2g
      have h21 : 2 = 1 := (natUnit 2).mp h2g
      omega
    · Hint "Both `{x}` and `{y}` are odd. `odd_sq_mod_four` gives `{x}^2 % 4 = 1` and
      `{y}^2 % 4 = 1`, so `{z}^2 % 4 = 2`. Use `squaresAtFour ({z} : ℤ) 0` and
      `natCast_sq_emod_four {z}` to derive a contradiction."
      Hint (hidden := true) "
      have hy : {y} % 2 = 1 := by omega
      have hx4 : {x} ^ 2 % 4 = 1 := odd_sq_mod_four {x} {hx}
      have hy4 : {y} ^ 2 % 4 = 1 := odd_sq_mod_four {y} hy
      have hz4 : {z} ^ 2 % 4 = 2 := by rw [← {hsq}, nat_add_mod, hx4, hy4]
      obtain ⟨hz01, _⟩ := squaresAtFour ({z} : ℤ) 0
      have hzcast : (({z} ^ 2 % 4 : ℕ) : ℤ) = ({z} : ℤ) ^ 2 % 4 := natCast_sq_emod_four {z}
      rw [hz4] at hzcast
      omega"
      have hy : y % 2 = 1 := by omega
      have hx4 : x ^ 2 % 4 = 1 := odd_sq_mod_four x hx
      have hy4 : y ^ 2 % 4 = 1 := odd_sq_mod_four y hy
      have hz4 : z ^ 2 % 4 = 2 := by rw [← hsq, nat_add_mod, hx4, hy4]
      obtain ⟨hz01, _⟩ := squaresAtFour (z : ℤ) 0
      have hzcast : ((z ^ 2 % 4 : ℕ) : ℤ) = (z : ℤ) ^ 2 % 4 := natCast_sq_emod_four z
      rw [hz4] at hzcast
      omega
  Hint "Now prove `{z} % 2 = 1` using `nat_sq_mod_two` on `{x}`, `{y}`, `{z}` and `nat_add_mod`."
  have hz2 : z % 2 = 1 := by
    have hzsq : z ^ 2 % 2 = z % 2 := nat_sq_mod_two z
    have hxsq : x ^ 2 % 2 = x % 2 := nat_sq_mod_two x
    have hysq : y ^ 2 % 2 = y % 2 := nat_sq_mod_two y
    have hsum : z ^ 2 % 2 = (x ^ 2 % 2 + y ^ 2 % 2) % 2 := by
      rw [← hsq, nat_add_mod]
    omega
  exact ⟨hpar, hz2⟩

end NTGame

Conclusion "
Every primitive triple has one odd leg, one even leg, and an odd hypotenuse. Notice how the
mod-`4` obstruction from level 1 did the real work — mod `2` alone could never have ruled out
two odd legs (`1 + 1 ≡ 0 mod 2` is a perfectly good even square!).

Because the odd leg `x` and the hypotenuse `z` are both odd, their sum `z + x` and difference
`z - x` are both even. Next, we split `z ± x` in half.
"

NewDefinition NTGame.T
NewTheorem NTGame.nat_mod_two_cases NTGame.nat_add_mod NTGame.nat_sq_mod_two
  NTGame.odd_sq_mod_four NTGame.dvd_two_of_mod_two_eq_zero
