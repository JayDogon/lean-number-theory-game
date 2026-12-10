import Game.Levels.Clock.L02_moveUnits

open scoped BigOperators

World "Clock"
Level 3
Title "Fermat's little theorem"

Introduction "
Given a nonzero residue `a : ZMod p` (`ha : a ≠ 0`) for prime `p`, prove Fermat's Little
Theorem:

    a ^ (p - 1) = 1

Notice why `a ≠ 0` is essential: `0 ^ (p - 1) = 0 ≠ 1` (since `p ≥ 2`). Even `p = 2` works
smoothly: the only nonzero element is `1`, and `1 ^ 1 = 1`.

Your plan uses the permutation identity `moveUnits` from Level 2:

1. Lift `a` into the unit group as `let u : (ZMod p)ˣ := Units.mk0 a ha`.
2. Apply `moveUnits p u` to get `(∏ v : (ZMod p)ˣ, u * v) = ∏ v : (ZMod p)ˣ, v`.
3. Split the left product with `prod_mul_distrib_univ`, collapse the constant product with
   `prod_const_univ`, and replace `Fintype.card (ZMod p)ˣ` with `p - 1` via `zmod_card_units`.
4. Cancel the common product `V = ∏ v : (ZMod p)ˣ, v` **in the unit group** using
   `units_mul_right_cancel` and `one_mul` to obtain `u ^ (p - 1) = 1`.
5. Project the unit equality down to `ZMod p` using `congrArg (fun x : (ZMod p)ˣ => (x : ZMod p))`,
   then rewrite with `units_val_pow`, `units_val_mk0`, and `units_val_one`.

As an example of `congrArg`: if `h : u = 1` in `(ZMod 7)ˣ`, then
`congrArg (fun x : (ZMod 7)ˣ => (x : ZMod 7)) h` proves `(u : ZMod 7) = ((1 : (ZMod 7)ˣ) : ZMod 7)`.
"

/-- **Fermat's Little Theorem:** for prime `p` and nonzero `a : ZMod p`, `a ^ (p - 1) = 1`. -/
TheoremDoc NTGame.fermat as "fermat" in "Proved here"

namespace NTGame

/-- Fermat's Little Theorem in `ZMod p`: every nonzero element satisfies `a ^ (p - 1) = 1`. -/
Statement fermat (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    a ^ (p - 1) = 1 := by
  Hint "Start by lifting `{a}` to a unit: `let u : (ZMod {p})ˣ := Units.mk0 {a} {ha}`."
  Hint (hidden := true) "Type `let u : (ZMod {p})ˣ := Units.mk0 {a} {ha}` and then
  `have hmove := moveUnits {p} u`."
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hmove : (∏ v : (ZMod p)ˣ, u * v) = ∏ v : (ZMod p)ˣ, v := moveUnits p u
  Hint "Now distribute the product on the left of `hmove` and evaluate the constant factor
  using `prod_mul_distrib_univ`, `prod_const_univ`, and `zmod_card_units`."
  Hint (hidden := true) "Type `rw [prod_mul_distrib_univ, prod_const_univ, zmod_card_units] at hmove`."
  rw [prod_mul_distrib_univ, prod_const_univ, zmod_card_units] at hmove
  Hint "You have `u ^ ({p} - 1) * V = V` in `(ZMod {p})ˣ`. Cancel the right factor `V` with
  `units_mul_right_cancel` (remember `1 * V = V` via `one_mul`) to prove `have hu : u ^ ({p} - 1) = 1`."
  Hint (hidden := true) "Prove `hu` with:
  ```lean
  have hu : u ^ ({p} - 1) = 1 := by
    apply units_mul_right_cancel (c := ∏ v : (ZMod {p})ˣ, v)
    rw [one_mul]
    exact hmove
  ```"
  have hu : u ^ (p - 1) = 1 := by
    apply units_mul_right_cancel (c := ∏ v : (ZMod p)ˣ, v)
    rw [one_mul]
    exact hmove
  Hint "Project `hu : u ^ ({p} - 1) = 1` from `(ZMod {p})ˣ` back to `ZMod {p}` with `congrArg`,
  then rewrite using `units_val_pow`, `units_val_mk0`, and `units_val_one`."
  Hint (hidden := true) "Finish with:
  ```lean
  have hval := congrArg (fun x : (ZMod {p})ˣ => (x : ZMod {p})) hu
  rw [units_val_pow, units_val_mk0, units_val_one] at hval
  exact hval
  ```"
  have hval : ((u ^ (p - 1) : (ZMod p)ˣ) : ZMod p) = ((1 : (ZMod p)ˣ) : ZMod p) :=
    congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hu
  rw [units_val_pow, units_val_mk0, units_val_one] at hval
  exact hval

end NTGame

Conclusion "
You proved **Fermat's Little Theorem** directly from the unit permutation:

    a ^ (p - 1) = 1   for every a ≠ 0 in ZMod p (p prime).

Translated via `sameClock` (Level 1), this is the classical congruence: whenever an integer
`A` is not divisible by `p`, `p ∣ A ^ (p - 1) - 1`. In Level 6, `fermat` will eliminate
every prime `p ≡ 3 (mod 4)` from having a square root of `-1`.
"

NewDefinition Units.mk0
NewTheorem NTGame.prod_mul_distrib_univ NTGame.prod_const_univ NTGame.zmod_card_units
  NTGame.units_mul_right_cancel one_mul congrArg
  NTGame.units_val_mk0 NTGame.units_val_pow NTGame.units_val_one
