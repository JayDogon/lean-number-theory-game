import Game.Levels.Triples.L05_readParameters

World "Triples"
Level 6
Title "Build a primitive triangle"

Introduction "
Now prove the converse to `readParameters`: every valid pair of Euclid parameters `Params m k`
(`0 < k < m`, `m.Coprime k`, `m % 2 ≠ k % 2`) produces a **primitive** Pythagorean triple:

    T (m ^ 2 - k ^ 2) (2 * m * k) (m ^ 2 + k ^ 2)

There are two obligations:

1. **The right-triangle identity:** `(m ^ 2 - k ^ 2) ^ 2 + (2 * m * k) ^ 2 = (m ^ 2 + k ^ 2) ^ 2`.
   Because `m ^ 2 - k ^ 2` uses truncated subtraction on `ℕ`, establish the guard `k ^ 2 ≤ m ^ 2`
   with `sq_le_sq_of_le`, transport equality to `ℤ` via `natCast_inj_iff`, normalize casts with
   `push_cast [hkle]`, and close with `ring`.
2. **Primitivity:** `(m ^ 2 - k ^ 2).Coprime (2 * m * k)`. Suppose a prime `ℓ` divides both
   legs:
   * `ℓ ≠ 2` because `m` and `k` have opposite parity, making `m ^ 2 - k ^ 2` odd (use
     `mod_two_eq_zero_of_dvd_two` and `nat_sq_mod_two`).
   * Since `ℓ ∣ 2 * (m * k)` and `ℓ ≠ 2`, `euclidProduct` and `boundDivisor` rule out `ℓ ∣ 2`,
     leaving `ℓ ∣ m` or `ℓ ∣ k`.
   * From `m ^ 2 = (m ^ 2 - k ^ 2) + k ^ 2`, `linearCombo` transfers divisibility to the other
     square, and `euclidProduct` forces `ℓ` to divide both `m` and `k`, contradicting
     `m.Coprime k`.
"

/-- Every valid parameter pair `Params m k` generates a primitive Pythagorean triple. -/
TheoremDoc NTGame.makeTriangle as "makeTriangle" in "Proved here"

namespace NTGame

/-- Valid Euclid parameters always yield a primitive Pythagorean triple. -/
Statement makeTriangle (m k : ℕ) (h : Params m k) :
    T (m ^ 2 - k ^ 2) (2 * m * k) (m ^ 2 + k ^ 2) := by
  Hint "Unpack `{h} : Params {m} {k}` into `hk, hkm, hcop, hpar`, and establish the subtraction
  guard `hkle : {k} ^ 2 ≤ {m} ^ 2` using `sq_le_sq_of_le`."
  obtain ⟨hk, hkm, hcop, hpar⟩ := h
  have hkle : k ^ 2 ≤ m ^ 2 := sq_le_sq_of_le k m (by omega)
  Hint "First prove the Pythagorean identity by casting to `ℤ` via `natCast_inj_iff`, then
  `push_cast [hkle]` and `ring`."
  Hint (hidden := true) "
  have hsq : ({m} ^ 2 - {k} ^ 2) ^ 2 + (2 * {m} * {k}) ^ 2 = ({m} ^ 2 + {k} ^ 2) ^ 2 := by
    apply (natCast_inj_iff _ _).mp
    push_cast [{hkle}]
    ring"
  have hsq : (m ^ 2 - k ^ 2) ^ 2 + (2 * m * k) ^ 2 = (m ^ 2 + k ^ 2) ^ 2 := by
    apply (natCast_inj_iff _ _).mp
    push_cast [hkle]
    ring
  Hint "Now prove `({m} ^ 2 - {k} ^ 2).Coprime (2 * {m} * {k})`. Split on whether the gcd is
  `1`; if not, extract a common prime `ℓ` with `primeFactor` and `gcdTest`, rule out `ℓ = 2`
  by parity, and apply `euclidProduct` and `linearCombo` to contradict `{hcop}`."
  Hint (hidden := true) "
  have hprim : ({m} ^ 2 - {k} ^ 2).Coprime (2 * {m} * {k}) := by
    by_cases hg : Nat.gcd ({m} ^ 2 - {k} ^ 2) (2 * {m} * {k}) = 1
    · exact hg
    · exfalso
      have h2mk : 0 < 2 * {m} * {k} := by nlinarith
      have hpos : 0 < Nat.gcd ({m} ^ 2 - {k} ^ 2) (2 * {m} * {k}) :=
        gcd_pos_of_pos_right ({m} ^ 2 - {k} ^ 2) (2 * {m} * {k}) h2mk
      have hgt : 1 < Nat.gcd ({m} ^ 2 - {k} ^ 2) (2 * {m} * {k}) := by omega
      obtain ⟨ℓ, hℓ, hℓg⟩ := primeFactor (Nat.gcd ({m} ^ 2 - {k} ^ 2) (2 * {m} * {k})) hgt
      obtain ⟨hℓ1, hℓ2⟩ := (gcdTest ℓ ({m} ^ 2 - {k} ^ 2) (2 * {m} * {k})).mp hℓg
      have hℓne2 : ℓ ≠ 2 := by
        intro h2
        rw [h2] at hℓ1
        have hmod0 : ({m} ^ 2 - {k} ^ 2) % 2 = 0 := mod_two_eq_zero_of_dvd_two ({m} ^ 2 - {k} ^ 2) hℓ1
        have hm2 : {m} ^ 2 % 2 = {m} % 2 := nat_sq_mod_two {m}
        have hk2 : {k} ^ 2 % 2 = {k} % 2 := nat_sq_mod_two {k}
        have hsub : ({m} ^ 2 - {k} ^ 2) + {k} ^ 2 = {m} ^ 2 := by omega
        have hsum : (({m} ^ 2 - {k} ^ 2) + {k} ^ 2) % 2 =
            (({m} ^ 2 - {k} ^ 2) % 2 + {k} ^ 2 % 2) % 2 := nat_add_mod ({m} ^ 2 - {k} ^ 2) ({k} ^ 2) 2
        rw [hsub] at hsum
        omega
      have hℓmk : ℓ ∣ {m} * {k} := by
        rw [Nat.mul_assoc] at hℓ2
        rcases euclidProduct ℓ 2 ({m} * {k}) hℓ hℓ2 with hℓd2 | hℓdmk
        · exfalso
          have hle2 : ℓ ≤ 2 := boundDivisor ℓ 2 (by omega) hℓd2
          have hge2 : 2 ≤ ℓ := prime_two_le ℓ hℓ
          omega
        · exact hℓdmk
      have hsub : ({m} ^ 2 - {k} ^ 2) + {k} ^ 2 = {m} ^ 2 := by omega
      have hcast : (({m} ^ 2 : ℕ) : ℤ) =
          (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) + (({k} ^ 2 : ℕ) : ℤ) := by
        have htmp := natCast_add_eq ({m} ^ 2 - {k} ^ 2) ({k} ^ 2)
        rw [hsub] at htmp
        exact htmp
      have hℓm_and_k : ℓ ∣ {m} ∧ ℓ ∣ {k} := by
        rcases euclidProduct ℓ {m} {k} hℓ hℓmk with hℓm | hℓk
        · have hℓm2 : ℓ ∣ {m} ^ 2 := chainDivisor ℓ {m} ({m} ^ 2) hℓm ⟨{m}, by ring⟩
          have h1z : (ℓ : ℤ) ∣ (({m} ^ 2 : ℕ) : ℤ) := (natCast_dvd_natCast_iff ℓ ({m} ^ 2)).mpr hℓm2
          have h2z : (ℓ : ℤ) ∣ (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) :=
            (natCast_dvd_natCast_iff ℓ ({m} ^ 2 - {k} ^ 2)).mpr hℓ1
          have hkz : (({k} ^ 2 : ℕ) : ℤ) =
              1 * (({m} ^ 2 : ℕ) : ℤ) + (-1) * (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) := by linarith
          have hcomb := linearCombo (ℓ : ℤ) (({m} ^ 2 : ℕ) : ℤ) (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) 1 (-1) h1z h2z
          rw [← hkz] at hcomb
          have hℓk2 : ℓ ∣ {k} * {k} := by
            have h' : ℓ ∣ {k} ^ 2 := (natCast_dvd_natCast_iff ℓ ({k} ^ 2)).mp hcomb
            have hkk : {k} ^ 2 = {k} * {k} := by ring
            rw [hkk] at h'
            exact h'
          have hℓk : ℓ ∣ {k} := by
            rcases euclidProduct ℓ {k} {k} hℓ hℓk2 with h1 | h1
            · exact h1
            · exact h1
          exact ⟨hℓm, hℓk⟩
        · have hℓk2 : ℓ ∣ {k} ^ 2 := chainDivisor ℓ {k} ({k} ^ 2) hℓk ⟨{k}, by ring⟩
          have h1z : (ℓ : ℤ) ∣ (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) :=
            (natCast_dvd_natCast_iff ℓ ({m} ^ 2 - {k} ^ 2)).mpr hℓ1
          have h2z : (ℓ : ℤ) ∣ (({k} ^ 2 : ℕ) : ℤ) := (natCast_dvd_natCast_iff ℓ ({k} ^ 2)).mpr hℓk2
          have hmz : (({m} ^ 2 : ℕ) : ℤ) =
              1 * (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) + 1 * (({k} ^ 2 : ℕ) : ℤ) := by linarith
          have hcomb := linearCombo (ℓ : ℤ) (({m} ^ 2 - {k} ^ 2 : ℕ) : ℤ) (({k} ^ 2 : ℕ) : ℤ) 1 1 h1z h2z
          rw [← hmz] at hcomb
          have hℓm2 : ℓ ∣ {m} * {m} := by
            have h' : ℓ ∣ {m} ^ 2 := (natCast_dvd_natCast_iff ℓ ({m} ^ 2)).mp hcomb
            have hmm : {m} ^ 2 = {m} * {m} := by ring
            rw [hmm] at h'
            exact h'
          have hℓm : ℓ ∣ {m} := by
            rcases euclidProduct ℓ {m} {m} hℓ hℓm2 with h1 | h1
            · exact h1
            · exact h1
          exact ⟨hℓm, hℓk⟩
      have hℓ1' : ℓ ∣ 1 := by
        have hℓmk_g : ℓ ∣ Nat.gcd {m} {k} := (gcdTest ℓ {m} {k}).mpr hℓm_and_k
        rw [{hcop}] at hℓmk_g
        exact hℓmk_g
      have hℓeq1 : ℓ = 1 := (natUnit ℓ).mp hℓ1'
      have hℓge2 : 2 ≤ ℓ := prime_two_le ℓ hℓ
      omega"
  have hprim : (m ^ 2 - k ^ 2).Coprime (2 * m * k) := by
    by_cases hg : Nat.gcd (m ^ 2 - k ^ 2) (2 * m * k) = 1
    · exact hg
    · exfalso
      have h2mk : 0 < 2 * m * k := by nlinarith
      have hpos : 0 < Nat.gcd (m ^ 2 - k ^ 2) (2 * m * k) :=
        gcd_pos_of_pos_right (m ^ 2 - k ^ 2) (2 * m * k) h2mk
      have hgt : 1 < Nat.gcd (m ^ 2 - k ^ 2) (2 * m * k) := by omega
      obtain ⟨ℓ, hℓ, hℓg⟩ := primeFactor (Nat.gcd (m ^ 2 - k ^ 2) (2 * m * k)) hgt
      obtain ⟨hℓ1, hℓ2⟩ := (gcdTest ℓ (m ^ 2 - k ^ 2) (2 * m * k)).mp hℓg
      have hℓne2 : ℓ ≠ 2 := by
        intro h2
        rw [h2] at hℓ1
        have hmod0 : (m ^ 2 - k ^ 2) % 2 = 0 := mod_two_eq_zero_of_dvd_two (m ^ 2 - k ^ 2) hℓ1
        have hm2 : m ^ 2 % 2 = m % 2 := nat_sq_mod_two m
        have hk2 : k ^ 2 % 2 = k % 2 := nat_sq_mod_two k
        have hsub : (m ^ 2 - k ^ 2) + k ^ 2 = m ^ 2 := by omega
        have hsum : ((m ^ 2 - k ^ 2) + k ^ 2) % 2 =
            ((m ^ 2 - k ^ 2) % 2 + k ^ 2 % 2) % 2 := nat_add_mod (m ^ 2 - k ^ 2) (k ^ 2) 2
        rw [hsub] at hsum
        omega
      have hℓmk : ℓ ∣ m * k := by
        rw [Nat.mul_assoc] at hℓ2
        rcases euclidProduct ℓ 2 (m * k) hℓ hℓ2 with hℓd2 | hℓdmk
        · exfalso
          have hle2 : ℓ ≤ 2 := boundDivisor ℓ 2 (by omega) hℓd2
          have hge2 : 2 ≤ ℓ := prime_two_le ℓ hℓ
          omega
        · exact hℓdmk
      have hsub : (m ^ 2 - k ^ 2) + k ^ 2 = m ^ 2 := by omega
      have hcast : ((m ^ 2 : ℕ) : ℤ) =
          ((m ^ 2 - k ^ 2 : ℕ) : ℤ) + ((k ^ 2 : ℕ) : ℤ) := by
        have htmp := natCast_add_eq (m ^ 2 - k ^ 2) (k ^ 2)
        rw [hsub] at htmp
        exact htmp
      have hℓm_and_k : ℓ ∣ m ∧ ℓ ∣ k := by
        rcases euclidProduct ℓ m k hℓ hℓmk with hℓm | hℓk
        · have hℓm2 : ℓ ∣ m ^ 2 := chainDivisor ℓ m (m ^ 2) hℓm ⟨m, by ring⟩
          have h1z : (ℓ : ℤ) ∣ ((m ^ 2 : ℕ) : ℤ) := (natCast_dvd_natCast_iff ℓ (m ^ 2)).mpr hℓm2
          have h2z : (ℓ : ℤ) ∣ ((m ^ 2 - k ^ 2 : ℕ) : ℤ) :=
            (natCast_dvd_natCast_iff ℓ (m ^ 2 - k ^ 2)).mpr hℓ1
          have hkz : ((k ^ 2 : ℕ) : ℤ) =
              1 * ((m ^ 2 : ℕ) : ℤ) + (-1) * ((m ^ 2 - k ^ 2 : ℕ) : ℤ) := by linarith
          have hcomb := linearCombo (ℓ : ℤ) ((m ^ 2 : ℕ) : ℤ) ((m ^ 2 - k ^ 2 : ℕ) : ℤ) 1 (-1) h1z h2z
          rw [← hkz] at hcomb
          have hℓk2 : ℓ ∣ k * k := by
            have h' : ℓ ∣ k ^ 2 := (natCast_dvd_natCast_iff ℓ (k ^ 2)).mp hcomb
            have hkk : k ^ 2 = k * k := by ring
            rw [hkk] at h'
            exact h'
          have hℓk : ℓ ∣ k := by
            rcases euclidProduct ℓ k k hℓ hℓk2 with h1 | h1
            · exact h1
            · exact h1
          exact ⟨hℓm, hℓk⟩
        · have hℓk2 : ℓ ∣ k ^ 2 := chainDivisor ℓ k (k ^ 2) hℓk ⟨k, by ring⟩
          have h1z : (ℓ : ℤ) ∣ ((m ^ 2 - k ^ 2 : ℕ) : ℤ) :=
            (natCast_dvd_natCast_iff ℓ (m ^ 2 - k ^ 2)).mpr hℓ1
          have h2z : (ℓ : ℤ) ∣ ((k ^ 2 : ℕ) : ℤ) := (natCast_dvd_natCast_iff ℓ (k ^ 2)).mpr hℓk2
          have hmz : ((m ^ 2 : ℕ) : ℤ) =
              1 * ((m ^ 2 - k ^ 2 : ℕ) : ℤ) + 1 * ((k ^ 2 : ℕ) : ℤ) := by linarith
          have hcomb := linearCombo (ℓ : ℤ) ((m ^ 2 - k ^ 2 : ℕ) : ℤ) ((k ^ 2 : ℕ) : ℤ) 1 1 h1z h2z
          rw [← hmz] at hcomb
          have hℓm2 : ℓ ∣ m * m := by
            have h' : ℓ ∣ m ^ 2 := (natCast_dvd_natCast_iff ℓ (m ^ 2)).mp hcomb
            have hmm : m ^ 2 = m * m := by ring
            rw [hmm] at h'
            exact h'
          have hℓm : ℓ ∣ m := by
            rcases euclidProduct ℓ m m hℓ hℓm2 with h1 | h1
            · exact h1
            · exact h1
          exact ⟨hℓm, hℓk⟩
      have hℓ1' : ℓ ∣ 1 := by
        have hℓmk_g : ℓ ∣ Nat.gcd m k := (gcdTest ℓ m k).mpr hℓm_and_k
        rw [hcop] at hℓmk_g
        exact hℓmk_g
      have hℓeq1 : ℓ = 1 := (natUnit ℓ).mp hℓ1'
      have hℓge2 : 2 ≤ ℓ := prime_two_le ℓ hℓ
      omega
  exact ⟨hsq, hprim⟩

end NTGame

Conclusion "
Notice why the opposite-parity hypothesis `m % 2 ≠ k % 2` was indispensable: if `m` and `k`
were both odd (say `m = 3, k = 1`), both `m ^ 2 - k ^ 2 = 8` and `2 * m * k = 6` would be even,
yielding the non-primitive triple `(8, 6, 10)`.

Before assembling the full classification boss, take a brief algebraic detour that bridges
right triangles to the binary quadratic forms of Worlds 8 and 9.
"

NewTheorem NTGame.sq_le_sq_of_le NTGame.mod_two_eq_zero_of_dvd_two
