import Game.Levels.Clock.L05_onlySigns

World "Clock"
Level 6
Title "A root of minus one forces 1 mod 4"

Introduction "
We say `-d` has a modular square root modulo `p`, written `Root d p`, when

    ∃ r : ZMod p, r ^ 2 = -(d : ZMod p)

In particular, `Root 1 p` says there exists `r : ZMod p` with `r ^ 2 = -1`. For example,
`2 ^ 2 = 4 = -1` in `ZMod 5` (`5 % 4 = 1`), and `5 ^ 2 = 25 = -1` in `ZMod 13` (`13 % 4 = 1`).
What about `p = 3, 7, 11`? None of them has a square root of `-1`.

Prove why: for any **odd** prime `p` (`hp2 : p ≠ 2`), if `Root 1 p` holds then `p % 4 = 1`.

**Strategy.** Suppose for contradiction `p % 4 ≠ 1`. Since `p` is an odd prime
(`prime_odd_of_ne_two p Fact.out hp2`), we must have `p % 4 = 3`, so `p - 1 = 2 * (2 * k + 1)`
with `k := p / 4`. Take a root `r` with `r ^ 2 = -1` (use `push_cast` to simplify
`((1 : ℤ) : ZMod p)` to `1`):

1. Check `r ≠ 0` (otherwise `1 = 0`, contradicting `one_ne_zero`).
2. `fermat p r hr0` gives `r ^ (p - 1) = 1`.
3. On the other hand, `r ^ (p - 1) = (r ^ 2) ^ (2 * k + 1) = (-1) ^ (2 * k + 1) = -1`
   (using `pow_mul` and `neg_one_pow_odd k`).
4. Hence `(2 : ZMod p) = 1 + 1 = -1 + 1 = 0`, contradicting `two_ne_zero_zmod p hp2`.

Remember: `omega` handles integer/natural exponent arithmetic (`p - 1 = 2 * (2 * k + 1)`),
not powers in `ZMod p`. And `Fact.out` extracts `p.Prime` from the square-bracket instance
`[Fact p.Prime]`.
"

/-- If an odd prime `p` admits a square root of `-1` modulo `p`, then `p % 4 = 1`. -/
TheoremDoc NTGame.minusOneForcesFour as "minusOneForcesFour" in "Proved here"

namespace NTGame

/-- An odd prime with a modular square root of `-1` must satisfy `p % 4 = 1`. -/
Statement minusOneForcesFour (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : Root 1 p) :
    p % 4 = 1 := by
  Hint "Extract `hp : {p}.Prime := Fact.out` and `hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} hp {hp2}`,
  then start a proof by contradiction with `by_contra hne`."
  Hint (hidden := true) "Write:
  ```lean
  have hp : {p}.Prime := Fact.out
  have hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} hp {hp2}
  by_contra hne
  let k := {p} / 4
  have hexp : {p} - 1 = 2 * (2 * k + 1) := by omega
  ```"
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := prime_odd_of_ne_two p hp hp2
  by_contra hne
  let k := p / 4
  have hexp : p - 1 = 2 * (2 * k + 1) := by omega
  Hint "Unpack `{hr}` with `obtain ⟨r, hr2⟩ := {hr}` and normalize `((1 : ℤ) : ZMod {p})`
  using `push_cast at hr2`."
  Hint (hidden := true) "Type `obtain ⟨r, hr2⟩ := {hr}` then `push_cast at hr2`."
  obtain ⟨r, hr2⟩ := hr
  push_cast at hr2
  Hint "Show `hr0 : r ≠ 0` (using `one_ne_zero`), then evaluate `r ^ ({p} - 1)` in two ways:
  once via `fermat` (`= 1`) and once via `hexp`, `pow_mul`, `hr2`, and `neg_one_pow_odd k` (`= -1`)."
  Hint (hidden := true) "Prove `hr0` and the two evaluations:
  ```lean
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hr2
    have h10 : (1 : ZMod {p}) = 0 := by
      calc (1 : ZMod {p}) = -((0 : ZMod {p}) ^ 2) := by rw [hr2]; ring
        _ = 0 := by ring
    exact one_ne_zero h10
  have hflt : r ^ ({p} - 1) = 1 := fermat {p} r hr0
  have hneg : r ^ ({p} - 1) = -1 := by
    calc r ^ ({p} - 1) = r ^ (2 * (2 * k + 1)) := by rw [hexp]
      _ = (r ^ 2) ^ (2 * k + 1) := pow_mul r 2 (2 * k + 1)
      _ = (-1 : ZMod {p}) ^ (2 * k + 1) := by rw [hr2]
      _ = -1 := neg_one_pow_odd k
  ```"
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hr2
    have h10 : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = -((0 : ZMod p) ^ 2) := by rw [hr2]; ring
        _ = 0 := by ring
    exact one_ne_zero h10
  have hflt : r ^ (p - 1) = 1 := fermat p r hr0
  have hneg : r ^ (p - 1) = -1 := by
    calc r ^ (p - 1) = r ^ (2 * (2 * k + 1)) := by rw [hexp]
      _ = (r ^ 2) ^ (2 * k + 1) := pow_mul r 2 (2 * k + 1)
      _ = (-1 : ZMod p) ^ (2 * k + 1) := by rw [hr2]
      _ = -1 := neg_one_pow_odd k
  Hint "From `r ^ ({p} - 1) = 1` and `r ^ ({p} - 1) = -1`, deduce `(2 : ZMod {p}) = 0` and
  close with `two_ne_zero_zmod {p} {hp2}`."
  Hint (hidden := true) "Finish with:
  ```lean
  have h20 : (2 : ZMod {p}) = 0 := by
    calc (2 : ZMod {p}) = (1 : ZMod {p}) + 1 := by ring
      _ = r ^ ({p} - 1) + 1 := by rw [hflt]
      _ = (-1 : ZMod {p}) + 1 := by rw [hneg]
      _ = 0 := by ring
  exact two_ne_zero_zmod {p} {hp2} h20
  ```"
  have h20 : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = (1 : ZMod p) + 1 := by ring
      _ = r ^ (p - 1) + 1 := by rw [hflt]
      _ = (-1 : ZMod p) + 1 := by rw [hneg]
      _ = 0 := by ring
  exact two_ne_zero_zmod p hp2 h20

end NTGame

Conclusion "
Every prime `p ≡ 3 (mod 4)` is ruled out: raising a hypothetical square root of `-1` to the
power `p - 1` produces `1` by Fermat's Little Theorem and `-1` by the odd exponent `2k + 1`,
forcing `2 = 0` in `ZMod p`.

That is the **necessity** half of the classification. Next, you build units of any divisor
order `e ∣ p - 1` to prove the **sufficiency** half.
"

NewDefinition NTGame.Root
NewTheorem Fact.out NTGame.prime_odd_of_ne_two NTGame.neg_one_pow_odd
  NTGame.two_ne_zero_zmod one_ne_zero
