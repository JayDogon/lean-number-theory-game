import Game.Levels.Escape
import Game.Levels.Clock
import Game.Lib.ProgressionsTools
import Game.Doc.ProgressionsCards

World "Progressions"
Level 1
Title "A minus-one product needs a minus-one factor"

Introduction "
Welcome to **Primes with a return address**. In World 4 you showed there are infinitely many
primes altogether; here you will show that three individual residue classes — `3 mod 4`,
`5 mod 6`, and `1 mod 4` — each contain arbitrarily large primes. (Notice what this is *not*:
it is an elementary excursion on three specific classes, not Dirichlet's general theorem or
equidistribution.)

To force a prime factor in the class `q - 1` (that is, `-1 mod q`) for `q = 4` or `q = 6`,
look first at a product `a * b`:

    if (a * b) % q = q - 1,  then  a % q = q - 1  ∨  b % q = q - 1.

Why is this true for `q = 4` and `q = 6`, and **false** for `q = 8`?
Modulo `4`, the only units are `1` and `3` (`±1`); modulo `6`, the only units are `1` and `5`
(`±1`). Every other residue shares a factor with `q` and can never multiply to `q - 1`.
Modulo `8`, however, `3 * 5 = 15 ≡ 7 (mod 8)` — neither factor is `7 mod 8`! Do not assume
that an odd composite must have all its factors `1 mod 4` either: `35 = 5 * 7 ≡ 3 (mod 4)`
has one factor `1 mod 4` and one factor `3 mod 4`.

Three small **Library** cards are available:

* `Nat.mul_mod a b q : (a * b) % q = (a % q * (b % q)) % q`
* `mod_four_cases x : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3`
* `mod_six_cases x : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5`

For example, splitting `x % 4` with `rcases mod_four_cases x with h0 | h1 | h2 | h3` replaces
a nonlinear product modulo `4` by four fixed linear cases that `omega` can check directly.
"

/-- For `q ∈ {4, 6}`, if `(a * b) % q = q - 1` then `a % q = q - 1` or `b % q = q - 1`. -/
TheoremDoc NTGame.minusProduct as "minusProduct" in "Proved here"

namespace NTGame

/-- Modulo `4` or `6`, a product congruent to `-1` has at least one factor congruent to `-1`. -/
Statement minusProduct (q a b : ℕ) (hq : q = 4 ∨ q = 6) (h : (a * b) % q = q - 1) :
    a % q = q - 1 ∨ b % q = q - 1 := by
  Hint "Start by reducing the product modulo `{q}` using `Nat.mul_mod`, and split `{hq}` into
  the two moduli `q = 4` and `q = 6`."
  Hint (hidden := true) "Write `rw [Nat.mul_mod] at {h}` and `rcases {hq} with rfl | rfl`."
  rw [Nat.mul_mod] at h
  rcases hq with rfl | rfl
  · Hint "In the modulus `4` case, enumerate the four possible remainders of `{a}` modulo `4`
    with `mod_four_cases`: even remainders cannot multiply to `3 mod 4`, remainder `1` forces
    `{b} % 4 = 3`, and remainder `3` already wins on the left."
    Hint (hidden := true) "Split with `rcases mod_four_cases {a} with ha | ha | ha | ha`,
    rewrite `{h}` with `ha`, and close each branch (`omega` for the impossible cases, `right`
    then `omega` for `1`, `left` then `exact ha` for `3`)."
    rcases mod_four_cases a with ha | ha | ha | ha
    · rw [ha] at h; omega
    · rw [ha] at h; right; omega
    · rw [ha] at h; omega
    · left; exact ha
  · Hint "Now do the same for modulus `6` using `mod_six_cases`: remainders `0, 2, 3, 4` share
    a factor with `6` and cannot multiply to `5 mod 6`; remainder `1` forces `{b} % 6 = 5`;
    remainder `5` wins on the left."
    Hint (hidden := true) "Split with `rcases mod_six_cases {a} with ha | ha | ha | ha | ha | ha`,
    rewrite `{h}` with `ha`, and close the four impossible cases with `omega`, `1` with
    `right; omega`, and `5` with `left; exact ha`."
    rcases mod_six_cases a with ha | ha | ha | ha | ha | ha
    · rw [ha] at h; omega
    · rw [ha] at h; right; omega
    · rw [ha] at h; omega
    · rw [ha] at h; omega
    · rw [ha] at h; omega
    · left; exact ha

end NTGame

Conclusion "
You checked directly why `q = 4` and `q = 6` have the minus-one factor property: the only
units modulo `4` or `6` are `±1`, so a product cannot reach `-1` without a factor already
sitting at `-1`.

In Level 2, strong induction turns this two-factor lemma into a **prime** factor congruent to
`-1` modulo `q`.
"

NewTheorem Nat.mul_mod NTGame.mod_four_cases NTGame.mod_six_cases
