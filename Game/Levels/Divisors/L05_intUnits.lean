import Game.Levels.Divisors.L04_natUnit

World "Divisors"
Level 5
Title "Units of the integers"

Introduction "
In `ℕ`, only `1` divides `1`. In `ℤ`, signs enter: both `1` and `-1` divide `1`, because
`1 = 1 * 1` and `1 = (-1) * (-1)`. Are there any others?

To reduce the question on `ℤ` to the theorem `natUnit` you just proved on `ℕ`, take the
**natural absolute value** `Int.natAbs` (written `u.natAbs : ℕ`, the nonnegative magnitude
of `u : ℤ`). Two library cards connect `ℤ` to `ℕ`:

* `Int.natAbs_mul a b : (a * b).natAbs = a.natAbs * b.natAbs`
* `Int.natAbs_eq a : a = ↑a.natAbs ∨ a = -↑a.natAbs`

This level also introduces **disjunction** (`∨`, type `\\or` or copy `∨`):

* To *prove* `P ∨ Q`, pick a side with `left` (turns the goal into `P`) or `right` (turns
  the goal into `Q`).
* To *use* a hypothesis `h : P ∨ Q`, split into two cases with `rcases h with h₁ | h₂`.

In the forward direction, turn `1 = u * k` into `1 = u.natAbs * k.natAbs`, use `natUnit` to
conclude `u.natAbs = 1`, and split signs with `Int.natAbs_eq u`. In the backward direction,
split `u = 1 ∨ u = -1` and supply the witnesses `1` and `-1`.
"

/-- On `ℤ`, `u ∣ 1` if and only if `u = 1 ∨ u = -1`. -/
TheoremDoc NTGame.intUnits as "intUnits" in "Proved here"

namespace NTGame

/-- The divisors of `1` in `ℤ` are precisely `1` and `-1`. -/
Statement intUnits (u : ℤ) : u ∣ 1 ↔ u = 1 ∨ u = -1 := by
  Hint "Split the equivalence `↔` with `constructor`."
  constructor
  · Hint "Forward direction: assume `h : {u} ∣ 1` and unpack `k` with `hk : 1 = {u} * k`."
    intro h
    obtain ⟨k, hk⟩ := h
    Hint "Build `1 = {u}.natAbs * {k}.natAbs` using a `calc` block and `Int.natAbs_mul`,
    then pack `{u}.natAbs ∣ 1` and apply `natUnit`."
    Hint (hidden := true) "
    have habs : 1 = {u}.natAbs * {k}.natAbs := calc
      1 = (1 : ℤ).natAbs := rfl
      _ = ({u} * {k}).natAbs := by rw [{hk}]
      _ = {u}.natAbs * {k}.natAbs := Int.natAbs_mul {u} {k}
    have hdvd : {u}.natAbs ∣ 1 := ⟨{k}.natAbs, habs⟩
    have hu1 : {u}.natAbs = 1 := Iff.mp (natUnit {u}.natAbs) hdvd"
    have habs : 1 = u.natAbs * k.natAbs := calc
      1 = (1 : ℤ).natAbs := rfl
      _ = (u * k).natAbs := by rw [hk]
      _ = u.natAbs * k.natAbs := Int.natAbs_mul u k
    have hdvd : u.natAbs ∣ 1 := ⟨k.natAbs, habs⟩
    have hu1 : u.natAbs = 1 := Iff.mp (natUnit u.natAbs) hdvd
    Hint "Now `{hu1} : {u}.natAbs = 1`. Split on the sign of `{u}` using
    `rcases Int.natAbs_eq {u} with hpos | hneg`."
    rcases Int.natAbs_eq u with hpos | hneg
    · Hint "In this branch `{hpos} : {u} = ↑{u}.natAbs`. Choose the left disjunct with
      `left`, then rewrite with `{hpos}` and `{hu1}`."
      left
      rw [hpos, hu1]
      rfl
    · Hint "In this branch `{hneg} : {u} = -↑{u}.natAbs`. Choose the right disjunct with
      `right`, then rewrite with `{hneg}` and `{hu1}`."
      right
      rw [hneg, hu1]
      rfl
  · Hint "Backward direction: `intro h` and split the disjunction with
    `rcases h with h1 | hm1`."
    intro h
    rcases h with h1 | hm1
    · Hint "When `{h1} : {u} = 1`, supply the witness `1` (`use 1`, `rw [{h1}]`, `ring`)."
      Branch
        rw [h1]
      use 1
      rw [h1]
      ring
    · Hint "When `{hm1} : {u} = -1`, supply the witness `-1` (`use -1`, `rw [{hm1}]`, `ring`)."
      use -1
      rw [hm1]
      ring

end NTGame


Conclusion "
An element `u` of a commutative ring is called a **unit** (`IsUnit u` in Lean) precisely
when it has a multiplicative inverse — equivalently, when `u ∣ 1`. So `intUnits` proves
from scratch that the units of `ℤ` are exactly `1` and `-1`.

Notice how `left`, `right`, and `rcases … with h₁ | h₂` work as exact opposites for `∨`,
just as `exact ⟨…, …⟩` and `obtain ⟨…, …⟩` did for `∃` and `∧`.
"

NewTactic left right
NewDefinition Int.natAbs
NewTheorem Int.natAbs_mul Int.natAbs_eq
