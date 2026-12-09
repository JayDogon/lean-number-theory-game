import Game.Levels.Clock.L07_subperiod

World "Clock"
Level 8
Title "Boss: when does minus one have a square root?"

Introduction "
Put the entire **Clock** world together to characterize exactly which primes `p` admit a
square root of `-1` modulo `p`:

    Root 1 p ↔ p = 2 ∨ p % 4 = 1

Notice that this public theorem takes an ordinary hypothesis `hp : p.Prime`, **not**
`[Fact p.Prime]`, so future worlds can invoke it directly from a plain primality proof.
Whenever a branch needs field structure or unit-group cards from Levels 2–7, register the
local instance with `letI : Fact p.Prime := ⟨hp⟩`.

You have the complete toolbox:

* `minusOneForcesFour` handles the forward direction for odd primes.
* At `p = 2`, check which residue squares to `-1` (remember `(2 : ZMod 2) = 0`).
* When `p % 4 = 1`, `4 ∣ p - 1`: dial a unit `u` of order `4` with `subperiod`, examine its
  square in `ZMod p` using `onlySigns`, and rule out `1` using `units_ext` and
  `orderDivides`. Ask yourself carefully: once you know `↑(u ^ 2) = -1`, is the witness for
  `Root 1 p` equal to `↑u` or `↑(u ^ 2)`?

As a boss level, the worked script is up to you — open a hidden hint if you want a nudge at
any subgoal.
"

/-- **Boss (First supplementary law):** a prime `p` has a square root of `-1` modulo `p` iff
`p = 2` or `p % 4 = 1`. -/
TheoremDoc NTGame.minusOneClock as "minusOneClock" in "Proved here"

namespace NTGame

/-- A prime `p` admits a square root of `-1` in `ZMod p` if and only if `p = 2 ∨ p % 4 = 1`. -/
Statement minusOneClock (p : ℕ) (hp : p.Prime) :
    Root 1 p ↔ p = 2 ∨ p % 4 = 1 := by
  Hint "Split the `↔` with `constructor`."
  Hint (hidden := true) "Type `constructor` to separate the forward and backward implications."
  constructor
  · Hint "Forward direction: `intro hr`, then split on `by_cases hp2 : {p} = 2`. In the odd
    branch, install `letI : Fact {p}.Prime := ⟨{hp}⟩` and apply `minusOneForcesFour`."
    Hint (hidden := true) "Write:
    ```lean
    intro hr
    by_cases hp2 : {p} = 2
    · left
      exact hp2
    · right
      letI : Fact {p}.Prime := ⟨{hp}⟩
      exact minusOneForcesFour {p} hp2 hr
    ```"
    intro hr
    by_cases hp2 : p = 2
    · left
      exact hp2
    · right
      letI : Fact p.Prime := ⟨hp⟩
      exact minusOneForcesFour p hp2 hr
  · Hint "Backward direction: `intro h` and split `rcases h with rfl | h4` into `p = 2` and
    `p % 4 = 1`."
    Hint (hidden := true) "Type `intro h` then `rcases h with rfl | h4`."
    intro h
    rcases h with rfl | h4
    · Hint "At `p = 2`, exhibit `(1 : ZMod 2)` and use `(2 : ZMod 2) = 0` (via
      `zmod_natCast_eq_zero_iff_dvd`) to show `(1 : ZMod 2) ^ 2 = -1`."
      Hint (hidden := true) "Write:
      ```lean
      refine ⟨(1 : ZMod 2), ?_⟩
      have h2 : (2 : ZMod 2) = 0 := (zmod_natCast_eq_zero_iff_dvd 2 2).mpr ⟨1, by omega⟩
      push_cast
      calc (1 : ZMod 2) ^ 2 = (2 : ZMod 2) - 1 := by ring
        _ = 0 - 1 := by rw [h2]
        _ = -(1 : ZMod 2) := by ring
      ```"
      refine ⟨(1 : ZMod 2), ?_⟩
      have h2 : (2 : ZMod 2) = 0 := (zmod_natCast_eq_zero_iff_dvd 2 2).mpr ⟨1, by omega⟩
      push_cast
      calc (1 : ZMod 2) ^ 2 = (2 : ZMod 2) - 1 := by ring
        _ = 0 - 1 := by rw [h2]
        _ = -(1 : ZMod 2) := by ring
    · Hint "Install `letI : Fact {p}.Prime := ⟨{hp}⟩`, prove `4 ∣ {p} - 1`, and obtain a
      unit `u` of order `4` from `subperiod`."
      Hint (hidden := true) "Write:
      ```lean
      letI : Fact {p}.Prime := ⟨{hp}⟩
      have hp2 : 2 ≤ {p} := {hp}.two_le
      have h4dvd : 4 ∣ {p} - 1 := ⟨({p} - 1) / 4, by omega⟩
      obtain ⟨u, hu⟩ := subperiod {p} 4 (by omega) h4dvd
      ```"
      letI : Fact p.Prime := ⟨hp⟩
      have hp2 : 2 ≤ p := hp.two_le
      have h4dvd : 4 ∣ p - 1 := ⟨(p - 1) / 4, by omega⟩
      obtain ⟨u, hu⟩ := subperiod p 4 (by omega) h4dvd
      Hint "Now prove `((u ^ 2 : (ZMod {p})ˣ) : ZMod {p}) ^ 2 = 1` using `hu`,
      `pow_orderOf_eq_one_units`, `units_val_pow`, `pow_mul`, and `units_val_one`, then split
      with `onlySigns`."
      Hint (hidden := true) "Write:
      ```lean
      have hu4 : u ^ 4 = 1 := by
        rw [← hu]
        exact pow_orderOf_eq_one_units {p} u
      have hsq : ((u ^ 2 : (ZMod {p})ˣ) : ZMod {p}) ^ 2 = 1 := by
        calc ((u ^ 2 : (ZMod {p})ˣ) : ZMod {p}) ^ 2
            = (((u ^ 2) ^ 2 : (ZMod {p})ˣ) : ZMod {p}) := by rw [← units_val_pow]
          _ = ((u ^ (2 * 2) : (ZMod {p})ˣ) : ZMod {p}) := by rw [← pow_mul]
          _ = ((1 : (ZMod {p})ˣ) : ZMod {p}) := by rw [hu4]
          _ = 1 := units_val_one
      rcases onlySigns {p} ((u ^ 2 : (ZMod {p})ˣ) : ZMod {p}) hsq with h1 | hneg
      ```"
      have hu4 : u ^ 4 = 1 := by
        rw [← hu]
        exact pow_orderOf_eq_one_units p u
      have hsq : ((u ^ 2 : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
        calc ((u ^ 2 : (ZMod p)ˣ) : ZMod p) ^ 2
            = (((u ^ 2) ^ 2 : (ZMod p)ˣ) : ZMod p) := by rw [← units_val_pow]
          _ = ((u ^ (2 * 2) : (ZMod p)ˣ) : ZMod p) := by rw [← pow_mul]
          _ = ((1 : (ZMod p)ˣ) : ZMod p) := by rw [hu4]
          _ = 1 := units_val_one
      rcases onlySigns p ((u ^ 2 : (ZMod p)ˣ) : ZMod p) hsq with h1 | hneg
      · Hint "Rule out `↑(u ^ 2) = 1`: lift to `u ^ 2 = 1` using `units_ext`, apply
        `orderDivides` to get `4 ∣ 2`, and derive a contradiction."
        Hint (hidden := true) "Write:
        ```lean
        exfalso
        have hu2 : u ^ 2 = 1 := units_ext (by rw [h1, units_val_one])
        have hdvd : orderOf u ∣ 2 := orderDivides {p} u 2 hu2
        rw [hu] at hdvd
        obtain ⟨m, hm⟩ := hdvd
        omega
        ```"
        exfalso
        have hu2 : u ^ 2 = 1 := units_ext (by rw [h1, units_val_one])
        have hdvd : orderOf u ∣ 2 := orderDivides p u 2 hu2
        rw [hu] at hdvd
        obtain ⟨m, hm⟩ := hdvd
        omega
      · Hint "You have `((u ^ 2 : (ZMod {p})ˣ) : ZMod {p}) = -1`. Remember: the witness for
        `Root 1 {p}` is `(u : ZMod {p})`, not `u ^ 2`!"
        Hint (hidden := true) "Finish with:
        ```lean
        refine ⟨(u : ZMod {p}), ?_⟩
        push_cast
        rw [← units_val_pow]
        exact hneg
        ```"
        refine ⟨(u : ZMod p), ?_⟩
        push_cast
        rw [← units_val_pow]
        exact hneg

end NTGame

Conclusion "
You have proved the complete **modular square root of `-1` theorem** for primes:

    NTGame.minusOneClock (p : ℕ) (hp : p.Prime) : Root 1 p ↔ p = 2 ∨ p % 4 = 1

Every piece of the world played its role: unit permutation gave Fermat's Little Theorem,
Fermat ruled out `3 mod 4`, cyclicity dialed a quarter-period unit `u` of order `4`,
`onlySigns` pinned `u ^ 2` to `±1`, and `orderDivides` ruled out `1`.

This theorem now unlocks two branches of the atlas:

* **World 6 (Progressions):** proving there are infinitely many primes `p ≡ 1 (mod 4)` via
  the prime factors of `(2 * n!) ^ 2 + 1`.
* **World 8 (Lattice):** turning a modular root of `-1` into a sum of two squares `a² + b² = p`.
"

NewTheorem NTGame.units_ext
