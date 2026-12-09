import Game.Levels.Divisors.L03_twoSubtractions

World "Divisors"
Level 4
Title "The only natural unit"

Introduction "
Which natural numbers divide `1`? Recall that divisibility is **not** division: `0 ∣ 0` is
true (witness `0`, since `0 = 0 * 0`) and `0 ∣ 1` is false (there is no `t` with `1 = 0 * t`).
In `ℕ`, the only divisor of `1` is `1` itself.

The goal uses `↔` (*if and only if*, type `\\iff` or copy `↔`). Just like `∧`, an
equivalence `P ↔ Q` is a pair of two pieces — the forward implication `P → Q` and the
backward implication `Q → P` — so `constructor` splits it into two subgoals.

For the forward direction, unpacking `h : u ∣ 1` gives `k : ℕ` with `hk : 1 = u * k`. The
library card `Nat.eq_one_of_mul_eq_one_right` says:

    m * n = 1 → m = 1

Notice the orientation of the equation: `hk` has `1 = u * k`, while the card expects
`u * k = 1`. The `Eq.symm` card from World 1 turns an equation around: `hk.symm` (spelled in
full, `Eq.symm hk`) is a proof of `u * k = 1`, ready to hand to the library card. If you
prefer to name the flipped equation first, `have h1 : u * k = 1 := hk.symm` works too (so
does proving it with `rw [hk]`); naming it is bookkeeping, not the mathematics. For the
backward direction, supply the witness `1`.
"

/-- On `ℕ`, `u ∣ 1` if and only if `u = 1`. -/
TheoremDoc NTGame.natUnit as "natUnit" in "Proved here"

namespace NTGame

/-- The only natural number that divides `1` is `1`. -/
Statement natUnit (u : ℕ) : u ∣ 1 ↔ u = 1 := by
  Hint "Split the equivalence `↔` into its two implications with `constructor`."
  constructor
  · Hint "Forward direction: `{u} ∣ 1 → {u} = 1`. Assume the left side with `intro h`, then
    unpack it with `obtain ⟨k, hk⟩ := h`."
    intro h
    Hint "Unpack `{h} : {u} ∣ 1` into a witness and an equation."
    obtain ⟨k, hk⟩ := h
    Hint "You have `{hk} : 1 = {u} * {k}`, but `Nat.eq_one_of_mul_eq_one_right` wants
    `{u} * {k} = 1`. Turn the equation around with `{hk}.symm` (the `Eq.symm` card) and feed
    it to the library card."
    Hint (hidden := true) "Type `exact Nat.eq_one_of_mul_eq_one_right {hk}.symm`;
    `Eq.symm {hk}` is the same proof spelled in full. If you prefer to name the flipped
    equation first: `have h1 : {u} * {k} = 1 := {hk}.symm`, then
    `exact Nat.eq_one_of_mul_eq_one_right h1`."
    Branch
      exact Nat.eq_one_of_mul_eq_one_right (Eq.symm hk)
    Branch
      have h1 : u * k = 1 := hk.symm
      Hint "Apply `Nat.eq_one_of_mul_eq_one_right` to `{h1}`."
      exact Nat.eq_one_of_mul_eq_one_right h1
    Branch
      have h1 : u * k = 1 := by rw [hk]
      Hint "Apply `Nat.eq_one_of_mul_eq_one_right` to `{h1}`."
      exact Nat.eq_one_of_mul_eq_one_right h1
    exact Nat.eq_one_of_mul_eq_one_right hk.symm
  · Hint "Backward direction: `{u} = 1 → {u} ∣ 1`. Introduce the hypothesis and exhibit the
    witness `1`."
    Hint (hidden := true) "`intro hu`, `use 1`, `rw [hu]` (or `intro hu`, `rw [hu]` — `rw`
    closes `1 ∣ 1` by reflexivity)."
    intro hu
    Branch
      rw [hu]
    use 1
    rw [hu]

end NTGame


Conclusion "
You have proved `natUnit`: on `ℕ`, `u ∣ 1 ↔ u = 1`. Turning `hk` around with `.symm` was
the whole trick of the forward direction; naming the flipped equation with `have` first is
optional bookkeeping.

When you *use* an equivalence `e : P ↔ Q` in a later level, you have three clean ways:

* `Iff.mp e` (also written `e.mp`) gives the forward implication `P → Q`.
* `Iff.mpr e` (also written `e.mpr`) gives the backward implication `Q → P`.
* `rw [e]` rewrites `P` into `Q` directly inside a goal or hypothesis.

You will use `natUnit` immediately on the next level to find all divisors of `1` in `ℤ`,
and again in Euclid's world and the escape world.
"

NewTheorem Nat.eq_one_of_mul_eq_one_right Iff.mp Iff.mpr
