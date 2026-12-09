import Game.Levels.Euclid.L05_primeOrCoprime

World "Euclid"
Level 6
Title "Every number above 1 has a prime factor"

Introduction "
Take the **least** `d ≥ 2` that divides `n`. It is prime: a divisor `m` of `d` with
`2 ≤ m < d` would also divide `n` (by `chainDivisor`), contradicting leastness.

The well-ordering interface:

* `Nat.find hex : ℕ` is the least witness of `hex : ∃ d, P d` (here `n` itself is a
  candidate, since `2 ≤ n` and `n ∣ n`);
* `Nat.find_spec hex : P (Nat.find hex)` says the least witness satisfies `P`;
* `Nat.find_min' hex (hm : P m) : Nat.find hex ≤ m` says nothing smaller does.

To *prove* primality use `Nat.prime_def_lt'`:

    Nat.Prime p ↔ 2 ≤ p ∧ ∀ m, 2 ≤ m → m < p → ¬ m ∣ p

After `rw [Nat.prime_def_lt']` and `refine ⟨_, ?_⟩`, `intro m hm2 hmd hmdvd` opens the
universal statement; the goal is then `False` (that is what `¬ m ∣ p` means).
"

/-- Every `n > 1` has a prime divisor. -/
TheoremDoc NTGame.primeFactor as "primeFactor" in "Proved here"

namespace NTGame

/-- Every natural number above `1` has a prime factor. -/
Statement primeFactor (n : ℕ) (hn : 1 < n) : ∃ p : ℕ, p.Prime ∧ p ∣ n := by
  Hint "First record that a candidate exists: `have hex : ∃ d, 2 ≤ d ∧ d ∣ n := ⟨n, hn, 1, by ring⟩`
  (`1 < n` is the same as `2 ≤ n`, and `n = n * 1`)."
  have hex : ∃ d, 2 ≤ d ∧ d ∣ n := ⟨n, hn, 1, by ring⟩
  Hint "Unpack what the least witness satisfies: `obtain ⟨hd2, hdn⟩ := Nat.find_spec hex`."
  obtain ⟨hd2, hdn⟩ := Nat.find_spec hex
  Hint "Offer `Nat.find hex` as the prime: `refine ⟨Nat.find hex, ?_, hdn⟩`."
  refine ⟨Nat.find hex, ?_, hdn⟩
  Hint "Open primality with `rw [Nat.prime_def_lt']`, then `refine ⟨hd2, ?_⟩`."
  rw [Nat.prime_def_lt']
  refine ⟨hd2, ?_⟩
  Hint "Introduce a would-be smaller divisor: `intro m hm2 hmd hmdvd`."
  intro m hm2 hmd hmdvd
  Hint "`{m}` divides `n` too (`chainDivisor {m} (Nat.find hex) n {hmdvd} {hdn}`), so it is a
  candidate and `Nat.find_min'` gives `Nat.find hex ≤ {m}`; with `{hmd} : {m} < Nat.find hex`
  this is impossible (`omega`)."
  Hint (hidden := true) "`have hle : Nat.find hex ≤ {m} := Nat.find_min' hex ⟨{hm2}, chainDivisor {m} (Nat.find hex) n {hmdvd} {hdn}⟩`, then `omega`."
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨hm2, chainDivisor m (Nat.find hex) n hmdvd hdn⟩
  omega

end NTGame

Conclusion "
The library also has a *computable* least prime factor, `Nat.minFac n`, with
`Nat.minFac_prime : n ≠ 1 → (Nat.minFac n).Prime` and `Nat.minFac_dvd n : Nat.minFac n ∣ n`.
You proved the existence statement from well-ordering alone; those two names were kept out
of this level on purpose and are not needed later: `primeFactor` is your card from now on.
"

NewTheorem Nat.find_spec Nat.find_min' Nat.prime_def_lt'
NewDefinition Nat.find
