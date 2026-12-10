import Game.Levels.Progressions.L01_minusProduct

World "Progressions"
Level 2
Title "Extracting a minus-one prime factor"

Introduction "
Now lift Level 1 from two factors to a **prime** factor: for `q = 4` or `q = 6`, every
natural number `N` with `N % q = q - 1` has at least one prime divisor `p ∣ N` satisfying
`p % q = q - 1`.

Notice how clean this is: you do **not** need a list of all prime factors or multiplicity
bookkeeping. Use **strong induction on `N`** (just as in Bézout's identity):

1. Rule out `N = 0` and `N = 1` from `N % q = q - 1`, so `1 < N`.
2. Extract a prime factor `p ∣ N` using `primeFactor` from World 3, and unpack `N = p * b`.
3. Show `0 < b` and `b < N` strictly (using `2 ≤ p` and `Nat.mul_le_mul_right b hp2`).
4. Apply `minusProduct` to `p * b`: either `p % q = q - 1` (and you are done with `p`), or
   `b % q = q - 1`, in which case the strong induction hypothesis applies to the strictly
   smaller number `b < N`. Transport divisibility from `b` back to `N` with `chainDivisor`.

As a reminder of strong induction syntax: `induction N using Nat.strong_induction_on with`
followed by `| ind N ih =>` introduces `ih : ∀ m < N, m % q = q - 1 → …`.
"

/-- For `q ∈ {4, 6}`, every `N` with `N % q = q - 1` has a prime factor `p` with `p % q = q - 1`. -/
TheoremDoc NTGame.minusFactor as "minusFactor" in "Proved here"

namespace NTGame

/-- Every natural number congruent to `-1` modulo `4` or `6` has a prime factor congruent to `-1`. -/
Statement minusFactor (q N : ℕ) (hq : q = 4 ∨ q = 6) (h : N % q = q - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % q = q - 1 := by
  Hint "Set up strong induction on `{N}` using `Nat.strong_induction_on`."
  Hint (hidden := true) "Write:
  ```lean
  induction {N} using Nat.strong_induction_on with
  | ind {N} ih =>
  ```"
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    Hint "First rule out `{N} = 0` and `{N} = 1` (from `{hq}` and `{h}`) to get `1 < {N}`,
    then apply `primeFactor` to extract a prime divisor `p` and cofactor `b` with `{N} = p * b`."
    Hint (hidden := true) "Write:
    ```lean
    have hN1 : 1 < {N} := by rcases {hq} with rfl | rfl <;> omega
    obtain ⟨p, hp, hpN⟩ := primeFactor {N} hN1
    obtain ⟨b, hb⟩ := hpN
    ```"
    have hN1 : 1 < N := by rcases hq with rfl | rfl <;> omega
    obtain ⟨p, hp, hpN⟩ := primeFactor N hN1
    obtain ⟨b, hb⟩ := hpN
    Hint "Show the cofactor `b` is strictly smaller than `{N}`: since `p ≥ 2` and `{N} > 1`,
    first rule out `b = 0`, then use `Nat.mul_le_mul_right b hp.two_le` to bound `2 * b ≤ p * b`."
    Hint (hidden := true) "Write:
    ```lean
    have hp2 : 2 ≤ p := hp.two_le
    have hb0 : 0 < b := by
      by_contra h0
      have hbz : b = 0 := by omega
      rw [hbz] at hb
      omega
    have hbN : b < {N} := by
      have h2b : 2 * b ≤ p * b := Nat.mul_le_mul_right b hp2
      omega
    ```"
    have hp2 : 2 ≤ p := hp.two_le
    have hb0 : 0 < b := by
      by_contra h0
      have hbz : b = 0 := by omega
      rw [hbz] at hb
      omega
    have hbN : b < N := by
      have h2b : 2 * b ≤ p * b := Nat.mul_le_mul_right b hp2
      omega
    Hint "Apply `minusProduct` to `p * b`: one branch gives `p` immediately, and the other
    feeds `b < {N}` into the induction hypothesis `ih`, then chains divisibility with `chainDivisor`."
    Hint (hidden := true) "Finish with:
    ```lean
    have hmod : (p * b) % {q} = {q} - 1 := by rw [← hb]; exact {h}
    rcases minusProduct {q} p b {hq} hmod with hpmod | hbmod
    · exact ⟨p, hp, ⟨b, hb⟩, hpmod⟩
    · obtain ⟨r, hrp, hrb, hrmod⟩ := ih b hbN hbmod
      have hbN_dvd : b ∣ {N} := ⟨p, by rw [hb, Nat.mul_comm]⟩
      exact ⟨r, hrp, chainDivisor r b {N} hrb hbN_dvd, hrmod⟩
    ```"
    have hmod : (p * b) % q = q - 1 := by
      rw [← hb]
      exact h
    rcases minusProduct q p b hq hmod with hpmod | hbmod
    · exact ⟨p, hp, ⟨b, hb⟩, hpmod⟩
    · obtain ⟨r, hrp, hrb, hrmod⟩ := ih b hbN hbmod
      have hbN_dvd : b ∣ N := ⟨p, by rw [hb, Nat.mul_comm]⟩
      exact ⟨r, hrp, chainDivisor r b N hrb hbN_dvd, hrmod⟩

end NTGame

Conclusion "
Every number congruent to `-1` modulo `4` or `6` carries a prime factor in the same class,
proved cleanly by strong induction with no factorization lists.

Keep in mind that **not every** prime factor of `N` has to lie in that class: for example
`35 = 5 * 7 ≡ 3 (mod 4)`, where `5 ≡ 1 (mod 4)` and `7 ≡ 3 (mod 4)`. `minusFactor`
guarantees that *at least one* prime factor lands in `q - 1`.
"

NewTheorem Nat.mul_le_mul_right
