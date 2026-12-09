import Game.Levels.Triples.L02_oppositeLegs

World "Triples"
Level 3
Title "Split into exact halves"

Introduction "
Assume `x` is the odd leg (`x % 2 = 1`) of a positive primitive triple `(x, y, z)`. By
`oppositeLegs`, `y` is even and `z` is odd, and since `y > 0`, `x ^ 2 < z ^ 2` so `x < z`.

Therefore `z + x`, `z - x`, and `y` are all even. Define their exact halves:

    A := (z + x) / 2,    B := (z - x) / 2,    c := y / 2

![Halves for the triple (3, 4, 5): z = 5 = A + B with A = 4 and B = 1, x = 3 = A − B, and A·B = 4 = c² with c = y/2 = 2.](images/halves.svg)

*Figure: for `(x, y, z) = (3, 4, 5)` the halves are `A = 4`, `B = 1`, `c = 2`: `z = A + B`,
`x = A - B` and `A * B = 4 = c ^ 2`.*

The library card `halves` supplies the six linear identities (`0 < B`, `B < A`, `z = A + B`,
`x = A - B`, `2 * A = z + x`, `2 * B = z - x`). Two deeper facts remain for **you** to prove:

1. **Square product:** `A * B = c ^ 2`. From `A = x + B` and `z = x + 2 * B`, expand
   `(x + 2 * B) ^ 2 = x ^ 2 + 4 * A * B` and compare with `x ^ 2 + (2 * c) ^ 2 = z ^ 2`.
2. **Coprimality:** `A.Coprime B`. If `Nat.gcd A B ≠ 1`, then `primeFactor` yields a prime
   `p` dividing both `A` and `B`. By `linearCombo` on `x = A - B`, `p ∣ x`; from `p ∣ A` and
   `A * B = c ^ 2`, `euclidProduct` gives `p ∣ c` and hence `p ∣ 2 * c = y`, contradicting
   `x.Coprime y`.

Because this proof has three distinct invariants, switching to **Raw** mode makes multi-line
`have` and `calc` blocks easier to edit.
"

/-- For a positive primitive triple with odd `x`, `A = (z+x)/2`, `B = (z-x)/2`, `c = y/2`
satisfy `0 < B < A`, `z = A + B`, `x = A - B`, `y = 2*c`, `A * B = c^2`, and `A.Coprime B`. -/
TheoremDoc NTGame.splitHalves as "splitHalves" in "Proved here"

namespace NTGame

/-- Splitting a positive primitive triple (with odd `x`) into coprime halves whose product is a
square. -/
Statement splitHalves (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (h : T x y z) (ho : x % 2 = 1) :
    ∃ A B c : ℕ, 0 < B ∧ B < A ∧ z = A + B ∧ x = A - B ∧ y = 2 * c ∧
      A * B = c ^ 2 ∧ A.Coprime B := by
  Hint "Start by calling `oppositeLegs {x} {y} {z} {h}` to learn `{y}` is even and `{z}` is
  odd, then deduce `{x} < {z}` from `{hy} : 0 < {y}` and `lt_of_sq_lt_sq`."
  have hopp := oppositeLegs x y z h
  obtain ⟨hne, hz⟩ := hopp
  obtain ⟨hsq, hcop⟩ := h
  have hy2 : y % 2 = 0 := by omega
  have hlt : x < z := lt_of_sq_lt_sq x z (by nlinarith)
  Hint "Name the three halves with `let`: `let A := ({z} + {x}) / 2`, `let B := ({z} - {x}) / 2`,
  `let c := {y} / 2`, and unpack `halves {x} {z} {ho} {hz} {hlt}`."
  let A := (z + x) / 2
  let B := (z - x) / 2
  let c := y / 2
  obtain ⟨hB, hBA, hzAB, hxAB, h2A, h2B⟩ := halves x z ho hz hlt
  have hyc : y = 2 * c := by omega
  Hint "Invariant 1 (`A * B = c ^ 2`): note `A = {x} + B` and `{z} = {x} + 2 * B` by `omega`,
  then compute `{x} ^ 2 + 4 * (A * B) = {x} ^ 2 + 4 * c ^ 2` via `calc` and `ring`."
  Hint (hidden := true) "
  have hAB : {A} * {B} = {c} ^ 2 := by
    have hxB : {A} = {x} + {B} := by omega
    have hzB : {z} = {x} + 2 * {B} := by omega
    have h4 : {x} ^ 2 + 4 * ({A} * {B}) = {x} ^ 2 + 4 * {c} ^ 2 := by
      calc {x} ^ 2 + 4 * ({A} * {B})
          = {x} ^ 2 + 4 * (({x} + {B}) * {B}) := by rw [hxB]
        _ = ({x} + 2 * {B}) ^ 2 := by ring
        _ = {z} ^ 2 := by rw [← hzB]
        _ = {x} ^ 2 + {y} ^ 2 := by rw [{hsq}]
        _ = {x} ^ 2 + (2 * {c}) ^ 2 := by rw [{hyc}]
        _ = {x} ^ 2 + 4 * {c} ^ 2 := by ring
    omega"
  have hAB : A * B = c ^ 2 := by
    have hxB : A = x + B := by omega
    have hzB : z = x + 2 * B := by omega
    have h4 : x ^ 2 + 4 * (A * B) = x ^ 2 + 4 * c ^ 2 := by
      calc x ^ 2 + 4 * (A * B)
          = x ^ 2 + 4 * ((x + B) * B) := by rw [hxB]
        _ = (x + 2 * B) ^ 2 := by ring
        _ = z ^ 2 := by rw [← hzB]
        _ = x ^ 2 + y ^ 2 := by rw [hsq]
        _ = x ^ 2 + (2 * c) ^ 2 := by rw [hyc]
        _ = x ^ 2 + 4 * c ^ 2 := by ring
    omega
  Hint "Invariant 2 (`A.Coprime B`): split `by_cases hg : Nat.gcd A B = 1`. In the negative
  branch, `gcd_pos_of_pos_right` gives `1 < Nat.gcd A B`, so `primeFactor` produces a prime
  `p` dividing both `A` and `B`. Show `p ∣ {x}` (via `linearCombo` in `ℤ`) and `p ∣ {y}` (via
  `A * B = c * c` and `euclidProduct`), contradicting `{hcop}`."
  Hint (hidden := true) "
  have hABcop : {A}.Coprime {B} := by
    by_cases hg : Nat.gcd {A} {B} = 1
    · exact hg
    · exfalso
      have hpos : 0 < Nat.gcd {A} {B} := gcd_pos_of_pos_right {A} {B} {hB}
      have hgt : 1 < Nat.gcd {A} {B} := by omega
      obtain ⟨p, hp, hpg⟩ := primeFactor (Nat.gcd {A} {B}) hgt
      obtain ⟨hpA, hpB⟩ := (gcdTest p {A} {B}).mp hpg
      have hpAz : (p : ℤ) ∣ ({A} : ℤ) := (natCast_dvd_natCast_iff p {A}).mpr hpA
      have hpBz : (p : ℤ) ∣ ({B} : ℤ) := (natCast_dvd_natCast_iff p {B}).mpr hpB
      have hpxz : (p : ℤ) ∣ ({x} : ℤ) := by
        have hxint : ({x} : ℤ) = 1 * ({A} : ℤ) + (-1) * ({B} : ℤ) := by
          have : {A} = {x} + {B} := by omega
          have hcast : ({A} : ℤ) = ({x} : ℤ) + ({B} : ℤ) := by rw [this, natCast_add_eq]
          linarith
        rw [hxint]
        exact linearCombo (p : ℤ) ({A} : ℤ) ({B} : ℤ) 1 (-1) hpAz hpBz
      have hpx : p ∣ {x} := (natCast_dvd_natCast_iff p {x}).mp hpxz
      have hpc2 : p ∣ {c} * {c} := by
        have hABdvd : {A} ∣ {A} * {B} := ⟨{B}, by rfl⟩
        have hpAB : p ∣ {A} * {B} := chainDivisor p {A} ({A} * {B}) hpA hABdvd
        have hcc : {A} * {B} = {c} * {c} := by rw [{hAB}]; ring
        rw [hcc] at hpAB
        exact hpAB
      have hpc : p ∣ {c} := by
        rcases euclidProduct p {c} {c} hp hpc2 with h1 | h1
        · exact h1
        · exact h1
      have hpy : p ∣ {y} := by
        have hcy : {c} ∣ {y} := ⟨2, by rw [{hyc}, Nat.mul_comm]⟩
        exact chainDivisor p {c} {y} hpc hcy
      have hp1 : p ∣ 1 := by
        have hpxy : p ∣ Nat.gcd {x} {y} := (gcdTest p {x} {y}).mpr ⟨hpx, hpy⟩
        rw [{hcop}] at hpxy
        exact hpxy
      have hp_eq : p = 1 := (natUnit p).mp hp1
      have hp2 : 2 ≤ p := prime_two_le p hp
      omega"
  have hABcop : A.Coprime B := by
    by_cases hg : Nat.gcd A B = 1
    · exact hg
    · exfalso
      have hpos : 0 < Nat.gcd A B := gcd_pos_of_pos_right A B hB
      have hgt : 1 < Nat.gcd A B := by omega
      obtain ⟨p, hp, hpg⟩ := primeFactor (Nat.gcd A B) hgt
      obtain ⟨hpA, hpB⟩ := (gcdTest p A B).mp hpg
      have hpAz : (p : ℤ) ∣ (A : ℤ) := (natCast_dvd_natCast_iff p A).mpr hpA
      have hpBz : (p : ℤ) ∣ (B : ℤ) := (natCast_dvd_natCast_iff p B).mpr hpB
      have hpxz : (p : ℤ) ∣ (x : ℤ) := by
        have hxint : (x : ℤ) = 1 * (A : ℤ) + (-1) * (B : ℤ) := by
          have : A = x + B := by omega
          have hcast : (A : ℤ) = (x : ℤ) + (B : ℤ) := by rw [this, natCast_add_eq]
          linarith
        rw [hxint]
        exact linearCombo (p : ℤ) (A : ℤ) (B : ℤ) 1 (-1) hpAz hpBz
      have hpx : p ∣ x := (natCast_dvd_natCast_iff p x).mp hpxz
      have hpc2 : p ∣ c * c := by
        have hABdvd : A ∣ A * B := ⟨B, by rfl⟩
        have hpAB : p ∣ A * B := chainDivisor p A (A * B) hpA hABdvd
        have hcc : A * B = c * c := by rw [hAB]; ring
        rw [hcc] at hpAB
        exact hpAB
      have hpc : p ∣ c := by
        rcases euclidProduct p c c hp hpc2 with h1 | h1
        · exact h1
        · exact h1
      have hpy : p ∣ y := by
        have hcy : c ∣ y := ⟨2, by rw [hyc, Nat.mul_comm]⟩
        exact chainDivisor p c y hpc hcy
      have hp1 : p ∣ 1 := by
        have hpxy : p ∣ Nat.gcd x y := (gcdTest p x y).mpr ⟨hpx, hpy⟩
        rw [hcop] at hpxy
        exact hpxy
      have hp_eq : p = 1 := (natUnit p).mp hp1
      have hp2 : 2 ≤ p := prime_two_le p hp
      omega
  Hint "Package all seven invariants for `A`, `B`, `c`:
  `exact ⟨A, B, c, hB, hBA, hzAB, hxAB, hyc, hAB, hABcop⟩`."
  exact ⟨A, B, c, hB, hBA, hzAB, hxAB, hyc, hAB, hABcop⟩

end NTGame

Conclusion "
You have reduced the quadratic equation `x ^ 2 + y ^ 2 = z ^ 2` to a **multiplicative**
statement: two coprime positive numbers `A` and `B` whose product is a square `c ^ 2`.

Notice how every piece of Euclid's engine (`primeFactor`, `gcdTest`, `linearCombo`,
`euclidProduct`) was essential to show `A` and `B` share no common prime. Next, unique
factorisation forces `A` and `B` themselves to be squares.
"

NewTactic nlinarith
NewTheorem NTGame.halves NTGame.lt_of_sq_lt_sq NTGame.gcd_pos_of_pos_right NTGame.prime_two_le
