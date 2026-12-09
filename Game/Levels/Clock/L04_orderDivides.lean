import Game.Levels.Clock.L03_fermat

World "Clock"
Level 4
Title "The period divides every return"

Introduction "
For any unit `u : (ZMod p)ˣ`, its **multiplicative order** `orderOf u` is the smallest
positive exponent `d` such that `u ^ d = 1`. Think of it as the shortest period after which
repeated multiplication by `u` returns to `1`.

Your **Library** cards give only that *minimal positive exponent* definition:

* `orderOf_pos_units p u : 0 < orderOf u`
* `pow_orderOf_eq_one_units p u : u ^ orderOf u = 1`
* `orderOf_le_of_pow_eq_one_units p u hn h : 0 < n → u ^ n = 1 → orderOf u ≤ n`

Prove that if `u ^ k = 1` for **any** `k : ℕ` (including `k = 0`), then `orderOf u ∣ k`.

The idea is Euclidean division by `d := orderOf u`: write `k = r + d * q` with `r = k % d < d`
(via `Nat.mod_add_div k d` and `Nat.mod_lt k hd`). Since `u ^ d = 1` and `u ^ k = 1`, the
power rules `pow_add`, `pow_mul`, `one_pow`, and `mul_one` strip off `(u ^ d) ^ q = 1` and
leave `u ^ r = 1`. If `r > 0`, minimality gives `d ≤ r < d`, a contradiction; hence `r = 0`,
and `q` is the divisibility witness for `d ∣ k`.

As an example of `pow_add` and `pow_mul`: `x ^ (r + d * q)` rewrites via `pow_add` and
`pow_mul` to `x ^ r * (x ^ d) ^ q`.
"

/-- If `u ^ k = 1` in `(ZMod p)ˣ`, then `orderOf u ∣ k`. -/
TheoremDoc NTGame.orderDivides as "orderDivides" in "Proved here"

namespace NTGame

/-- The multiplicative order of a unit divides every exponent that sends it to `1`. -/
Statement orderDivides (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) (k : ℕ) (h : u ^ k = 1) :
    orderOf u ∣ k := by
  Hint "Set `let d := orderOf {u}`, `let q := {k} / d`, `let r := {k} % d`, and record
  `hd : 0 < d`, `hud : {u} ^ d = 1`, `hdiv : r + d * q = {k}`, and `hrlt : r < d`."
  Hint (hidden := true) "Start with:
  ```lean
  let d := orderOf {u}
  have hd : 0 < d := orderOf_pos_units {p} {u}
  have hud : {u} ^ d = 1 := pow_orderOf_eq_one_units {p} {u}
  let q := {k} / d
  let r := {k} % d
  have hdiv : r + d * q = {k} := Nat.mod_add_div {k} d
  have hrlt : r < d := Nat.mod_lt {k} hd
  ```"
  let d := orderOf u
  have hd : 0 < d := orderOf_pos_units p u
  have hud : u ^ d = 1 := pow_orderOf_eq_one_units p u
  let q := k / d
  let r := k % d
  have hdiv : r + d * q = k := Nat.mod_add_div k d
  have hrlt : r < d := Nat.mod_lt k hd
  Hint "Deduce `hur : {u} ^ r = 1` by splitting `{u} ^ {k} = {u} ^ r * ({u} ^ d) ^ q` and
  substituting `{u} ^ d = 1`."
  Hint (hidden := true) "Prove `hur` with:
  ```lean
  have hur : {u} ^ r = 1 := by
    have h1 : {u} ^ r * ({u} ^ d) ^ q = 1 := by
      rw [← pow_mul, ← pow_add, hdiv]
      exact {h}
    rw [hud, one_pow, mul_one] at h1
    exact h1
  ```"
  have hur : u ^ r = 1 := by
    have h1 : u ^ r * (u ^ d) ^ q = 1 := by
      rw [← pow_mul, ← pow_add, hdiv]
      exact h
    rw [hud, one_pow, mul_one] at h1
    exact h1
  Hint "Now prove `hr0 : r = 0` by contradiction: if `r ≠ 0`, then `0 < r`, so
  `orderOf_le_of_pow_eq_one_units` gives `d ≤ r`, contradicting `r < d`."
  Hint (hidden := true) "Write:
  ```lean
  have hr0 : r = 0 := by
    by_contra hrne
    have hrpos : 0 < r := by omega
    have hle : d ≤ r := orderOf_le_of_pow_eq_one_units {p} {u} hrpos hur
    omega
  ```"
  have hr0 : r = 0 := by
    by_contra hrne
    have hrpos : 0 < r := by omega
    have hle : d ≤ r := orderOf_le_of_pow_eq_one_units p u hrpos hur
    omega
  Hint "With `r = 0` and `r + d * q = {k}`, you have `{k} = d * q`. Supply the witness `q`."
  Hint (hidden := true) "Close the goal with `refine ⟨q, ?_⟩`, then `rw [← hdiv, hr0]`, then `ring`."
  refine ⟨q, ?_⟩
  rw [← hdiv, hr0]
  ring

end NTGame

Conclusion "
Every exponent returning `u` to `1` is a multiple of `orderOf u` — including `k = 0`, where
`q = 0` and `r = 0` work with no special case.

Combining `orderDivides` with `fermat` immediately tells you that `orderOf u ∣ p - 1` for
every unit `u : (ZMod p)ˣ`. You will use `orderDivides` twice more in this world: to pin
down the exact order of a power of a generator in Level 7, and to rule out `u ^ 2 = 1` when
`orderOf u = 4` in the boss.
"

NewDefinition orderOf
NewTheorem NTGame.orderOf_pos_units NTGame.pow_orderOf_eq_one_units
  NTGame.orderOf_le_of_pow_eq_one_units pow_add pow_mul one_pow mul_one
