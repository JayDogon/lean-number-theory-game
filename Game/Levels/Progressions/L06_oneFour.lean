import Game.Levels.Progressions.L05_fiveSix

World "Progressions"
Level 6
Title "Boss: unboundedly many primes 1 mod 4"

Introduction "
Prove `UnboundedClass 4 1`: beyond every `n : ℕ`, there is a prime `p > n` with `p % 4 = 1`.

Unlike Levels 4 and 5, you **cannot** force a `1 mod 4` prime by multiplying factors modulo
`4` (`3 * 3 ≡ 1 mod 4`). Instead, you now hold World 5's boss theorem `minusOneClock`:

    minusOneClock p hp : Root 1 p ↔ p = 2 ∨ p % 4 = 1

Construct an odd number greater than `1` of the form `t ^ 2 + 1` where every integer from
`1` to `n` divides `t` (and `2 ∣ t` as well, so `t ^ 2 + 1` is odd!). Think about what
happens to **any** prime factor `p` of `t ^ 2 + 1`:

* Can `p` equal `2`?
* Can `p` be at most `n`?
* What equation does `(t : ZMod p)` satisfy in `ZMod p`?

As a boss level, the worked script is not displayed here — use the hidden hints if you want
a nudge at any step.
"

/-- **Boss:** there are arbitrarily large primes congruent to `1` modulo `4`. -/
TheoremDoc NTGame.oneFour as "oneFour" in "Proved here"

namespace NTGame

/-- The primes congruent to `1` modulo `4` form an unbounded class. -/
Statement oneFour : UnboundedClass 4 1 := by
  Hint "Introduce `n`, define `t := 2 * Nat.factorial n`, and verify `1 < t ^ 2 + 1` (remember
  `0 < Nat.factorial n` even at `n = 0`), then pick any prime factor `p` of `t ^ 2 + 1` with
  `primeFactor`."
  Hint (hidden := true) "Start with:
  ```lean
  intro n
  let t := 2 * Nat.factorial n
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hgt1 : 1 < t ^ 2 + 1 := by
    have ht2 : 2 ≤ t := by omega
    have htsq : 4 ≤ t ^ 2 := by
      calc 4 = 2 * 2 := by ring
        _ ≤ t * t := Nat.mul_le_mul ht2 ht2
        _ = t ^ 2 := by ring
    omega
  obtain ⟨p, hp, hpdvd⟩ := primeFactor (t ^ 2 + 1) hgt1
  ```"
  intro n
  let t := 2 * Nat.factorial n
  have hfacpos : 0 < Nat.factorial n := Nat.factorial_pos n
  have hgt1 : 1 < t ^ 2 + 1 := by
    have ht2 : 2 ≤ t := by omega
    have htsq : 4 ≤ t ^ 2 := by
      calc 4 = 2 * 2 := by ring
        _ ≤ t * t := Nat.mul_le_mul ht2 ht2
        _ = t ^ 2 := by ring
    omega
  obtain ⟨p, hp, hpdvd⟩ := primeFactor (t ^ 2 + 1) hgt1
  Hint "Next prove two bounds on `p`: (1) `p ≠ 2`, because `t ^ 2` is even so `t ^ 2 + 1` is
  odd; and (2) `n < p`, using `inFactorial`, `chainDivisor`, and `avoidOne` on `t ^ 2` and
  `t ^ 2 + 1`."
  Hint (hidden := true) "Prove `hp2 : p ≠ 2` and `hlt : n < p`:
  ```lean
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    obtain ⟨k, hk⟩ := hpdvd
    have hteven : 2 ∣ t ^ 2 := ⟨2 * Nat.factorial n * Nat.factorial n, by ring⟩
    obtain ⟨m, hm⟩ := hteven
    omega
  have hlt : n < p := by
    by_contra hle
    have hppos : 2 ≤ p := hp.two_le
    have hpfac : p ∣ Nat.factorial n := inFactorial p n (by omega) (by omega)
    have hpt : p ∣ t :=
      chainDivisor p (Nat.factorial n) t hpfac ⟨2, by rw [Nat.mul_comm]⟩
    have hpt2 : p ∣ t ^ 2 := chainDivisor p t (t ^ 2) hpt ⟨t, by ring⟩
    have havoid := avoidOne p (t ^ 2) (t ^ 2 + 1) hp hpt2 hpdvd
    exact havoid.1 rfl
  ```"
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    obtain ⟨k, hk⟩ := hpdvd
    have hteven : 2 ∣ t ^ 2 := ⟨2 * Nat.factorial n * Nat.factorial n, by ring⟩
    obtain ⟨m, hm⟩ := hteven
    omega
  have hlt : n < p := by
    by_contra hle
    have hppos : 2 ≤ p := hp.two_le
    have hpfac : p ∣ Nat.factorial n := inFactorial p n (by omega) (by omega)
    have hpt : p ∣ t :=
      chainDivisor p (Nat.factorial n) t hpfac ⟨2, by rw [Nat.mul_comm]⟩
    have hpt2 : p ∣ t ^ 2 := chainDivisor p t (t ^ 2) hpt ⟨t, by ring⟩
    have havoid := avoidOne p (t ^ 2) (t ^ 2 + 1) hp hpt2 hpdvd
    exact havoid.1 rfl
  Hint "Now translate `p ∣ t ^ 2 + 1` into `ZMod p` with `zmod_natCast_eq_zero_iff_dvd` to
  build `Root 1 p` with witness `(t : ZMod p)`, then apply `minusOneClock p hp` and rule out
  `p = 2`."
  Hint (hidden := true) "Finish with:
  ```lean
  have hroot : Root 1 p := by
    refine ⟨(t : ZMod p), ?_⟩
    have hzero : ((t ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
      (zmod_natCast_eq_zero_iff_dvd (t ^ 2 + 1) p).mpr hpdvd
    push_cast at hzero ⊢
    calc (t : ZMod p) ^ 2 = ((t : ZMod p) ^ 2 + 1) - 1 := by ring
      _ = 0 - 1 := by rw [hzero]
      _ = -1 := by ring
  rcases (minusOneClock p hp).mp hroot with rfl | hp4
  · exfalso
    exact hp2 rfl
  · exact ⟨p, hlt, hp, hp4⟩
  ```"
  have hroot : Root 1 p := by
    refine ⟨(t : ZMod p), ?_⟩
    have hzero : ((t ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
      (zmod_natCast_eq_zero_iff_dvd (t ^ 2 + 1) p).mpr hpdvd
    push_cast at hzero ⊢
    calc (t : ZMod p) ^ 2 = ((t : ZMod p) ^ 2 + 1) - 1 := by ring
      _ = 0 - 1 := by rw [hzero]
      _ = -1 := by ring
  rcases (minusOneClock p hp).mp hroot with rfl | hp4
  · exfalso
    exact hp2 rfl
  · exact ⟨p, hlt, hp, hp4⟩

end NTGame

Conclusion "
You have proved **all three** elementary unboundedness theorems — and by `infinite_of_unbounded`,
all three prime classes are infinite:

    NTGame.threeFour : UnboundedClass 4 3   ⇒   Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3}
    NTGame.fiveSix   : UnboundedClass 6 5   ⇒   Set.Infinite {p : ℕ | p.Prime ∧ p % 6 = 5}
    NTGame.oneFour   : UnboundedClass 4 1   ⇒   Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 1}

Notice the sharp contrast in mechanisms: `3 mod 4` and `5 mod 6` used a multiplicative
obstruction (only *some* prime factor is forced into `-1`), whereas `1 mod 4` used modular
reciprocity (`minusOneClock`), which forces **every** odd prime factor of `(2 * n!)² + 1`
into `1 mod 4`. This finishes the Progressions excursion; head to **Triples** and **Lattice**
to turn `minusOneClock` into Fermat's two-squares theorem!
"
