import Game.Levels.Euclid.L02_liftBezoutStep

World "Euclid"
Level 3
Title "Bézout's identity"

Introduction "
The gcd of `a` and `b` is an **integer** combination of them: `gcd a b = s * a + t * b` for
some integers `s, t` (possibly negative, which is why the statement lives in `ℤ` and the
naturals are cast with `↑`). The proof is Euclid's algorithm run backwards, by **strong
induction on `a`, for all `b` at once**:

    induction a using Nat.strong_induction_on generalizing b with
    | ind a ih => …

Inside the case, `ih : ∀ m, m < a → ∀ b, ∃ s t, …` is the claim for every smaller first
argument. Then `by_cases ha : a = 0`.

* If `a = 0`: `Nat.gcd 0 b = b` (`Nat.gcd_zero_left`), so `s = 0, t = 1` work. After
  `rw [ha, Nat.gcd_zero_left]` the goal is a ring identity in the casts: `refine ⟨0, 1, ?_⟩`
  and `ring`.
* Otherwise `b % a < a` (`Nat.mod_lt`, needing `0 < a`, which `omega` gets from `ha`), so
  `ih (b % a) … a` gives `u, v` with `gcd (b % a) a = u * (b % a) + v * a`. Rewrite the goal
  with `Nat.gcd_rec a b`, and apply `liftBezoutStep` with the division identity
  `divModCast a b : (b : ℤ) = (b / a) * a + b % a`. The new coefficients are
  `v - u * (b / a)` and `u`.

Strong induction, the `?_` hole in `refine`, and `let x : T := …` to name a term (here the
quotient `((b / a : ℕ) : ℤ)` if you like) are the new moves; the cards
`Nat.gcd_rec`, `Nat.gcd_zero_left`, `Nat.mod_lt`, `divModCast` are the facts. `gcd 0 0 = 0`
is covered by the first case with `b = 0`.
"

/-- Bézout: `Nat.gcd a b = s * a + t * b` for some integers `s`, `t`. -/
TheoremDoc NTGame.bezout as "bezout" in "Proved here"

namespace NTGame

/-- Bézout's identity: the gcd is an integer linear combination. -/
Statement bezout (a b : ℕ) : ∃ s t : ℤ, (Nat.gcd a b : ℤ) = s * (a : ℤ) + t * (b : ℤ) := by
  Hint "Start the strong induction: `induction {a} using Nat.strong_induction_on generalizing {b} with`
  and on the next line (Shift+Enter) `| ind {a} ih => by_cases ha : {a} = 0` — or put the
  `by_cases` on its own line, indented under the case."
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    Hint "Now `{ih}` is the claim for every `m < {a}`. Split on whether `{a} = 0`:
    `by_cases ha : {a} = 0`."
    by_cases ha : a = 0
    · Hint "With `{ha} : {a} = 0`, rewrite the goal: `rw [{ha}, Nat.gcd_zero_left]`; then give the
      witnesses `0` and `1` with `refine ⟨0, 1, ?_⟩` and finish by `ring`."
      rw [ha, Nat.gcd_zero_left]
      refine ⟨0, 1, ?_⟩
      Hint (hidden := true) "`ring` (after `push_cast` if a cast of `0` is in the way)."
      push_cast
      ring
    · Hint "`{a} ≠ 0`, so `0 < {a}` and `{b} % {a} < {a}` (`Nat.mod_lt {b} (by omega)`). Apply
      the induction hypothesis to `{b} % {a}` and `{a}`:
      `obtain ⟨u, v, huv⟩ := {ih} ({b} % {a}) (Nat.mod_lt {b} (by omega)) {a}`."
      Branch
        -- naming the quotient with `let` keeps the terms short
        let q : ℤ := ((b / a : ℕ) : ℤ)
        obtain ⟨u, v, huv⟩ := ih (b % a) (Nat.mod_lt b (by omega)) a
        rw [Nat.gcd_rec a b]
        refine ⟨v - u * q, u, ?_⟩
        exact liftBezoutStep q ((b % a : ℕ) : ℤ) a b _ u v (divModCast a b) huv
      obtain ⟨u, v, huv⟩ := ih (b % a) (Nat.mod_lt b (by omega)) a
      Hint "Rewrite the goal with one Euclid step, `rw [Nat.gcd_rec {a} {b}]`, so that it mentions
      `Nat.gcd ({b} % {a}) {a}`; then the coefficients are `{v} - {u} * ({b} / {a})` and `{u}`, and
      `liftBezoutStep` with `divModCast {a} {b}` and `{huv}` closes it."
      rw [Nat.gcd_rec a b]
      refine ⟨v - u * ((b / a : ℕ) : ℤ), u, ?_⟩
      Hint (hidden := true) "`exact liftBezoutStep ((b / a : ℕ) : ℤ) ((b % a : ℕ) : ℤ) {a} {b} _ {u} {v} (divModCast {a} {b}) {huv}`"
      exact liftBezoutStep ((b / a : ℕ) : ℤ) ((b % a : ℕ) : ℤ) a b _ u v (divModCast a b) huv

end NTGame

Conclusion "
No extended-gcd theorem was imported: the coefficients came out of the recursion, one
`liftBezoutStep` per Euclid step. Signed coefficients were essential: for `gcd 3 5 = 1` you
need `2 * 3 - 1 * 5`.

`bezout` is the engine of the next two levels and, through them, of unique factorisation.
"

NewTactic induction push_cast «let»
NewTheorem Nat.gcd_rec Nat.gcd_zero_left Nat.mod_lt Nat.mod_add_div NTGame.divModCast Nat.strong_induction_on
