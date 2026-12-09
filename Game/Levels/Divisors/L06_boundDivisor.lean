import Game.Levels.Divisors.L05_intUnits

World "Divisors"
Level 6
Title "A positive multiple bounds its divisor"

Introduction "
Every divisor of a **positive** natural number is at most that number: if `0 < b` and
`a ∣ b`, then `a ≤ b`.

Why is the hypothesis `hb : 0 < b` essential? Because `7 ∣ 0` is true (with witness `0`,
since `0 = 7 * 0`), yet `7 ≤ 0` is false. Without `0 < b`, the witness `t` in `b = a * t`
could be `0`.

Here is the mathematical route:

1. Unpack `h : a ∣ b` to get `t : ℕ` with `ht : b = a * t`.
2. Rule out `t = 0` using `by_cases h0 : t = 0`: if `t = 0`, substituting into `ht` clashes
   with `hb : 0 < b`. Hence `1 ≤ t`.
3. Multiply `1 ≤ t` on the left by `a` using the library card `Nat.mul_le_mul_left`:
   `Nat.mul_le_mul_left a ht1 : a * 1 ≤ a * t`.
4. Combine that inequality with `ht : b = a * t` to conclude `a ≤ b`.

This level introduces two new moves:

* `by_cases h0 : P` splits into two subgoals, one with `h0 : P` and one with `h0 : ¬ P`.
* `linarith` combines *given* linear inequalities and equalities over ordered rings or
  semirings. Notice its boundary: `linarith` cannot deduce `a ≤ b` directly from `0 < b`
  and `b = a * t` (that product is nonlinear), cannot solve divisibility, and cannot unpack
  truncated subtraction — it works once you hand it the linear inequality `a * 1 ≤ a * t`.

You can also finish step 4 explicitly with `calc` or `le_trans`.
"

/-- If `0 < b` and `a ∣ b` on `ℕ`, then `a ≤ b`. -/
TheoremDoc NTGame.boundDivisor as "boundDivisor" in "Proved here"

namespace NTGame

/-- Any natural divisor of a positive natural number `b` is at most `b`. -/
Statement boundDivisor (a b : ℕ) (hb : 0 < b) (h : a ∣ b) : a ≤ b := by
  Hint "Unpack `{h} : {a} ∣ {b}` into a witness `t` and equation `ht : {b} = {a} * t`."
  obtain ⟨t, ht⟩ := h
  Hint "First rule out `{t} = 0` to get `1 ≤ {t}`:
  `have ht1 : 1 ≤ {t} := by` followed by `by_cases h0 : {t} = 0`."
  Hint (hidden := true) "
  have ht1 : 1 ≤ {t} := by
    by_cases h0 : {t} = 0
    · rw [h0] at {ht}
      omega
    · omega"
  have ht1 : 1 ≤ t := by
    by_cases h0 : t = 0
    · Hint "Substitute `{h0}` into `{ht}` with `rw [{h0}] at {ht}`; then `{b} = {a} * 0`
      contradicts `{hb} : 0 < {b}` by `omega`."
      rw [h0] at ht
      omega
    · Hint "Since `{t} : ℕ` and `{t} ≠ 0`, `omega` closes `1 ≤ {t}`."
      omega
  Hint "Now multiply `{ht1} : 1 ≤ {t}` on the left by `{a}`:
  `have hmul : {a} * 1 ≤ {a} * {t} := Nat.mul_le_mul_left {a} {ht1}`."
  Hint (hidden := true) "Type `have hmul : {a} * 1 ≤ {a} * {t} := Nat.mul_le_mul_left {a} {ht1}`,
  then `linarith`."
  Branch
    have h1 : a ≤ a * 1 := by omega
    have h2 : a * 1 ≤ a * t := Nat.mul_le_mul_left a ht1
    have h3 : a * t ≤ b := by omega
    exact le_trans h1 (le_trans h2 h3)
  have hmul : a * 1 ≤ a * t := Nat.mul_le_mul_left a ht1
  Hint "You now have `{hmul} : {a} * 1 ≤ {a} * {t}` and `{ht} : {b} = {a} * {t}`. These are
  linear in `{a}`, `{b}`, and the term `{a} * {t}`, so `linarith` closes `{a} ≤ {b}`."
  linarith

end NTGame


Conclusion "
Notice the division of labour:

* `by_cases` and `hb : 0 < b` ruled out the degenerate witness `t = 0`.
* `Nat.mul_le_mul_left` supplied the *nonlinear* step `a * 1 ≤ a * t`.
* `linarith` combined the resulting linear facts `a * 1 ≤ a * t` and `b = a * t` to finish.

Remember `7 ∣ 0` whenever you apply `boundDivisor`: you always have to justify positivity
of the multiple first.
"

NewTactic by_cases linarith
NewTheorem Nat.mul_le_mul_left le_trans
