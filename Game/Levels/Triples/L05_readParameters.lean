import Game.Levels.Triples.L04_splitSquare

World "Triples"
Level 5
Title "Read off Euclid's parameters"

Introduction "
Now assemble `splitHalves` and `splitSquare` to extract Euclid's parameters `m, k` for any
positive primitive triple `(x, y, z)` with odd `x`:

    Params m k   means   0 < k ∧ k < m ∧ m.Coprime k ∧ m % 2 ≠ k % 2

and `(x, y, z) = (m ^ 2 - k ^ 2, 2 * m * k, m ^ 2 + k ^ 2)`.

Once `splitHalves` gives `A, B, c` and `splitSquare` writes `A = m ^ 2` and `B = k ^ 2`,
every piece of `Params m k` and the three formulas follows without guessing square roots:

* `0 < k` from `0 < B = k ^ 2` (`pos_of_sq_pos`);
* `k < m` from `k ^ 2 = B < A = m ^ 2` (`lt_of_sq_lt_sq`);
* `c = m * k` from `c ^ 2 = A * B = (m * k) ^ 2` (`eq_of_sq_eq_sq`), giving `y = 2 * m * k`;
* `m.Coprime k`: any common prime divisor of `m, k` also divides `A = m ^ 2` and `B = k ^ 2`,
  contradicting `A.Coprime B`;
* `m % 2 ≠ k % 2`: if `m` and `k` had the same parity, then `z = m ^ 2 + k ^ 2` would be even,
  contradicting `oppositeLegs`.
"

/-- Every positive primitive triple with odd `x` comes from valid Euclid parameters `m, k`. -/
TheoremDoc NTGame.readParameters as "readParameters" in "Proved here"

namespace NTGame

/-- Extract Euclid parameters `m, k` from a positive primitive triple with odd leg `x`. -/
Statement readParameters (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (h : T x y z) (ho : x % 2 = 1) :
    ∃ m k, Params m k ∧ z = m ^ 2 + k ^ 2 ∧ x = m ^ 2 - k ^ 2 ∧ y = 2 * m * k := by
  Hint "Keep `z % 2 = 1` from `oppositeLegs {x} {y} {z} {h}`, unpack `splitHalves`, and apply
  `splitSquare` to `A` and `B`."
  have hopp := oppositeLegs x y z h
  obtain ⟨_, hz2⟩ := hopp
  obtain ⟨A, B, c, hB, hBA, hzAB, hxAB, hyc, hAB, hABcop⟩ := splitHalves x y z hx hy h ho
  have hA : 0 < A := by omega
  obtain ⟨m, k, hm, hk⟩ := splitSquare A B c hA hB hABcop hAB
  Hint "Use `pos_of_sq_pos`, `lt_of_sq_lt_sq`, and `eq_of_sq_eq_sq` to establish `0 < {k}`,
  `{k} < {m}`, and `{c} = {m} * {k}`."
  have hkpos : 0 < k := pos_of_sq_pos k (by rw [← hk]; exact hB)
  have hkm : k < m := lt_of_sq_lt_sq k m (by rw [← hk, ← hm]; exact hBA)
  have hcmk : c = m * k := eq_of_sq_eq_sq c (m * k) (by rw [← hAB, hm, hk]; ring)
  Hint "Prove `{m}.Coprime {k}` by assuming `Nat.gcd {m} {k} ≠ 1` and taking a `primeFactor`
  `p` of `Nat.gcd {m} {k}`: then `p ∣ {A}` and `p ∣ {B}`, contradicting `A.Coprime B`."
  Hint (hidden := true) "
  have hmkcop : {m}.Coprime {k} := by
    by_cases hg : Nat.gcd {m} {k} = 1
    · exact hg
    · exfalso
      have hpos : 0 < Nat.gcd {m} {k} := gcd_pos_of_pos_right {m} {k} {hkpos}
      have hgt : 1 < Nat.gcd {m} {k} := by omega
      obtain ⟨p, hp, hpg⟩ := primeFactor (Nat.gcd {m} {k}) hgt
      obtain ⟨hpm, hpk⟩ := (gcdTest p {m} {k}).mp hpg
      have hpA : p ∣ {A} := chainDivisor p {m} {A} hpm ⟨{m}, by rw [{hm}]; ring⟩
      have hpB : p ∣ {B} := chainDivisor p {k} {B} hpk ⟨{k}, by rw [{hk}]; ring⟩
      have hp1 : p ∣ 1 := by
        have hpAB : p ∣ Nat.gcd {A} {B} := (gcdTest p {A} {B}).mpr ⟨hpA, hpB⟩
        rw [{hABcop}] at hpAB
        exact hpAB
      have hp_eq : p = 1 := (natUnit p).mp hp1
      have hp2 : 2 ≤ p := prime_two_le p hp
      omega"
  have hmkcop : m.Coprime k := by
    by_cases hg : Nat.gcd m k = 1
    · exact hg
    · exfalso
      have hpos : 0 < Nat.gcd m k := gcd_pos_of_pos_right m k hkpos
      have hgt : 1 < Nat.gcd m k := by omega
      obtain ⟨p, hp, hpg⟩ := primeFactor (Nat.gcd m k) hgt
      obtain ⟨hpm, hpk⟩ := (gcdTest p m k).mp hpg
      have hpA : p ∣ A := chainDivisor p m A hpm ⟨m, by rw [hm]; ring⟩
      have hpB : p ∣ B := chainDivisor p k B hpk ⟨k, by rw [hk]; ring⟩
      have hp1 : p ∣ 1 := by
        have hpAB : p ∣ Nat.gcd A B := (gcdTest p A B).mpr ⟨hpA, hpB⟩
        rw [hABcop] at hpAB
        exact hpAB
      have hp_eq : p = 1 := (natUnit p).mp hp1
      have hp2 : 2 ≤ p := prime_two_le p hp
      omega
  Hint "Finally show `{m} % 2 ≠ {k} % 2` by reducing `{z} = {m} ^ 2 + {k} ^ 2` modulo `2` with
  `nat_sq_mod_two` and `nat_add_mod`."
  have hpar : m % 2 ≠ k % 2 := by
    have hm2 : m ^ 2 % 2 = m % 2 := nat_sq_mod_two m
    have hk2 : k ^ 2 % 2 = k % 2 := nat_sq_mod_two k
    have hzm : z % 2 = (m ^ 2 % 2 + k ^ 2 % 2) % 2 := by
      rw [hzAB, hm, hk, nat_add_mod]
    omega
  refine ⟨m, k, ⟨hkpos, hkm, hmkcop, hpar⟩, ?_, ?_, ?_⟩
  · rw [hzAB, hm, hk]
  · rw [hxAB, hm, hk]
  · rw [hyc, hcmk]; ring

end NTGame

Conclusion "
Every positive primitive right triangle with odd first leg is produced by coprime,
opposite-parity parameters `0 < k < m`. (We proved existence here; uniqueness of `(m, k)` is
not needed for the classification.)

We still need the converse: do *all* valid parameters `Params m k` give a **primitive** right
triangle? That is the next level.
"

NewDefinition NTGame.Params
NewTheorem NTGame.eq_of_sq_eq_sq NTGame.pos_of_sq_pos
