import Game.Levels.Cox.L04_primeFormTwo

World "Cox"
Level 5
Title "Cube roots of unity and −3"

Introduction "
Door 2 asks when a prime `p` has the form `x ^ 2 + 3 * y ^ 2`. Again we open Lock 1
(**reciprocity**) first: whenever `p % 3 = 1`, `-3` has a square root modulo `p`:

    Root 3 p

You do **not** need Gauss's lemma or complex cube roots of unity here — finite-field cyclicity
(`subperiod` from World 5) gives it directly in `ZMod p`:

1. Since `p % 3 = 1`, we have `3 ∣ p - 1`, so `subperiod` produces a unit `u : (ZMod p)ˣ` of
   exact order `3`.
2. Set `w : ZMod p := (u : ZMod p)`. Then `w ^ 3 = 1` (via `pow_orderOf_eq_one_units`,
   `units_val_pow`, `units_val_one`) and `w ≠ 1` (otherwise `u = 1` by `units_ext`, forcing
   `orderOf u ≤ 1` by `orderOf_le_of_pow_eq_one_units`).
3. Factor `0 = w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1)` in the field `ZMod p`. Since `w - 1 ≠ 0`,
   `zmod_mul_eq_zero_iff` gives `w ^ 2 + w + 1 = 0`.
4. Finally, compute `(2 * w + 1) ^ 2 = 4 * (w ^ 2 + w + 1) - 3 = -3`.
"

/-- **[Reciprocity]** For every prime `p` with `p % 3 = 1`, `-3` is a square modulo `p`. -/
TheoremDoc NTGame.cubeRootToMinusThree as "cubeRootToMinusThree" in "Proved here"

namespace NTGame

/-- Every prime `p ≡ 1 mod 3` admits a square root of `-3` in `ZMod p`. -/
Statement cubeRootToMinusThree (p : ℕ) (hp : p.Prime) (hc : p % 3 = 1) :
    Root 3 p := by
  Hint "Install `letI : Fact {p}.Prime := ⟨{hp}⟩`, witness `3 ∣ {p} - 1`, and call `subperiod`
  to obtain a unit `u : (ZMod {p})ˣ` with `orderOf u = 3`."
  letI : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ∣ p - 1 := ⟨(p - 1) / 3, by omega⟩
  obtain ⟨u, hu⟩ := subperiod p 3 (by omega) h3
  let w : ZMod p := (u : ZMod p)
  Hint "Show `hw3 : {w} ^ 3 = 1` (from `pow_orderOf_eq_one_units`, `units_val_pow`,
  `units_val_one`) and `hwne : {w} ≠ 1` (via `units_ext` and `orderOf_le_of_pow_eq_one_units`)."
  Hint (hidden := true) "
  have hw3 : {w} ^ 3 = 1 := by
    have hu3 : {u} ^ 3 = 1 := by rw [← {hu}]; exact pow_orderOf_eq_one_units {p} {u}
    have hval : (({u} ^ 3 : (ZMod {p})ˣ) : ZMod {p}) = {w} ^ 3 := units_val_pow {u} 3
    rw [← hval, hu3, units_val_one]
  have hwne : {w} ≠ 1 := by
    intro h1
    have hpow1 : {u} ^ 1 = 1 := units_ext (by
      rw [units_val_pow, units_val_one]
      change {w} ^ 1 = 1
      rw [h1]
      ring)
    have hle : orderOf {u} ≤ 1 := orderOf_le_of_pow_eq_one_units {p} {u} (by omega) hpow1
    omega"
  have hw3 : w ^ 3 = 1 := by
    have hu3 : u ^ 3 = 1 := by
      rw [← hu]
      exact pow_orderOf_eq_one_units p u
    have hval : ((u ^ 3 : (ZMod p)ˣ) : ZMod p) = w ^ 3 := units_val_pow u 3
    rw [← hval, hu3, units_val_one]
  have hwne : w ≠ 1 := by
    intro h1
    have hpow1 : u ^ 1 = 1 := units_ext (by
      rw [units_val_pow, units_val_one]
      change w ^ 1 = 1
      rw [h1]
      ring)
    have hle : orderOf u ≤ 1 := orderOf_le_of_pow_eq_one_units p u (by omega) hpow1
    omega
  Hint "Factor `({w} - 1) * ({w} ^ 2 + {w} + 1) = {w} ^ 3 - 1 = 0`, apply `zmod_mul_eq_zero_iff`
  to get `{w} ^ 2 + {w} + 1 = 0`, and witness `2 * {w} + 1` for `Root 3 {p}`."
  Hint (hidden := true) "
  have hcycl : {w} ^ 2 + {w} + 1 = 0 := by
    have hfac : ({w} - 1) * ({w} ^ 2 + {w} + 1) = 0 := by
      calc ({w} - 1) * ({w} ^ 2 + {w} + 1) = {w} ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hw3]
        _ = 0 := by ring
    rcases (zmod_mul_eq_zero_iff {p} ({w} - 1) ({w} ^ 2 + {w} + 1)).mp hfac with h0 | h0
    · exfalso
      apply hwne
      calc {w} = ({w} - 1) + 1 := by ring
        _ = 0 + 1 := by rw [h0]
        _ = 1 := by ring
    · exact h0
  refine ⟨2 * {w} + 1, ?_⟩
  calc (2 * {w} + 1) ^ 2 = 4 * ({w} ^ 2 + {w} + 1) - 3 := by ring
    _ = 4 * 0 - 3 := by rw [hcycl]
    _ = -((3 : ℤ) : ZMod {p}) := by push_cast; ring"
  have hcycl : w ^ 2 + w + 1 = 0 := by
    have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hw3]
        _ = 0 := by ring
    rcases (zmod_mul_eq_zero_iff p (w - 1) (w ^ 2 + w + 1)).mp hfac with h0 | h0
    · exfalso
      apply hwne
      calc w = (w - 1) + 1 := by ring
        _ = 0 + 1 := by rw [h0]
        _ = 1 := by ring
    · exact h0
  refine ⟨2 * w + 1, ?_⟩
  calc (2 * w + 1) ^ 2 = 4 * (w ^ 2 + w + 1) - 3 := by ring
    _ = 4 * 0 - 3 := by rw [hcycl]
    _ = -((3 : ℤ) : ZMod p) := by push_cast; ring

end NTGame

Conclusion "
Lock 1 of Door 2 is open without a single complex number: a unit of order `3` in `ZMod p`
satisfies `w ^ 2 + w + 1 = 0`, so `(2 * w + 1) ^ 2 = -3`.

Next is Lock 2 (**descent**): when `smallMultiple` runs with `d = 3`, it leaves `m ∈ {1, 2, 3}`.
How do we eliminate `m = 2` and fold `m = 3`?
"

NewTheorem NTGame.zmod_mul_eq_zero_iff
