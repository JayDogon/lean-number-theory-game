import Game.Levels.Cox.L07_threeFromRoot

World "Cox"
Level 8
Title "Final boss: primes of the form x² + 3y²"

Introduction "
You have reached the final boss of **The prime atlas**:

    Rep 3 p ↔ p = 3 ∨ p % 3 = 1

Every tool you need is already earned and sitting in your inventory — both locks of Door 2
(`cubeRootToMinusThree` and `threeFromRoot`), prime divisor classification
(`prime_dvd_eq_one_or_self`), and mod-`3` residue tables (`int_sq_emod`, `int_emod_three_cases`).

Think through both directions before typing:
* If `p = a ^ 2 + 3 * b ^ 2`, what can `p % 3` be, and what does `p % 3 = 0` force for a prime `p`?
* Going back, handle the single exceptional prime `p = 3` directly, and check why `p % 3 = 1`
  automatically rules out `p = 2` before invoking your reciprocity and descent lemmas.
"

/-- **[Door 2 · Final Boss]** A prime `p` has the form `x ^ 2 + 3 * y ^ 2` iff `p = 3` or `p % 3 = 1`. -/
TheoremDoc NTGame.primeFormThree as "primeFormThree" in "Proved here"

namespace NTGame

/-- Classification of primes represented by `x ^ 2 + 3 * y ^ 2`. -/
Statement primeFormThree (p : ℕ) (hp : p.Prime) :
    Rep 3 p ↔ p = 3 ∨ p % 3 = 1 := by
  Hint "Split the equivalence into necessity and sufficiency."
  constructor
  · Hint "From `a ^ 2 + 3 * b ^ 2 = p`, reduce modulo `3` using `int_sq_emod a 3` and
    `int_emod_three_cases a`. When `3 ∣ p`, use `prime_dvd_eq_one_or_self`."
    Hint (hidden := true) "
    intro hrep
    obtain ⟨a, b, hab⟩ := hrep
    unfold Q at hab
    have hmod : ({p} : ℤ) % 3 = a ^ 2 % 3 := by omega
    rw [int_sq_emod a 3] at hmod
    rcases int_emod_three_cases a with ha | ha | ha
    · rw [ha] at hmod
      have h3p : 3 ∣ {p} := ⟨{p} / 3, by omega⟩
      rcases prime_dvd_eq_one_or_self {p} 3 {hp} h3p with h1 | h3
      · omega
      · left; omega
    · rw [ha] at hmod
      right; omega
    · rw [ha] at hmod
      right; omega"
    intro hrep
    obtain ⟨a, b, hab⟩ := hrep
    unfold Q at hab
    have hmod : (p : ℤ) % 3 = a ^ 2 % 3 := by omega
    rw [int_sq_emod a 3] at hmod
    rcases int_emod_three_cases a with ha | ha | ha
    · rw [ha] at hmod
      have h3p : 3 ∣ p := ⟨p / 3, by omega⟩
      rcases prime_dvd_eq_one_or_self p 3 hp h3p with h1 | h3
      · omega
      · left
        omega
    · rw [ha] at hmod
      right
      omega
    · rw [ha] at hmod
      right
      omega
  · Hint "Exhibit a concrete pair for `{p} = 3`. For `{p} % 3 = 1`, note `{p} ≠ 2` and chain
    `cubeRootToMinusThree` with `threeFromRoot`."
    Hint (hidden := true) "
    intro h
    rcases h with hp3 | hmod
    · refine ⟨0, 1, ?_⟩
      unfold Q
      rw [hp3]
      norm_num
    · have hp2 : {p} ≠ 2 := by omega
      exact threeFromRoot {p} {hp} hp2 (cubeRootToMinusThree {p} {hp} hmod)"
    intro h
    rcases h with hp3 | hmod
    · refine ⟨0, 1, ?_⟩
      unfold Q
      rw [hp3]
      norm_num
    · have hp2 : p ≠ 2 := by omega
      exact threeFromRoot p hp hp2 (cubeRootToMinusThree p hp hmod)

end NTGame

Conclusion "
Congratulations — you have completed **The prime atlas**! Look at the two doors you just
unlocked side by side (alongside Fermat's two-squares theorem from World 8):

    Rep 1 p  ↔  p = 2  ∨  p % 4 = 1
    Rep 2 p  ↔  p = 2  ∨  p % 8 = 1  ∨  p % 8 = 3
    Rep 3 p  ↔  p = 3  ∨  p % 3 = 1

Every arrow in all three theorems was built from the definition of divisibility upward, using
your own earlier lemmas — reciprocity to produce a modular root, Thue's box (`smallMultiple`)
to trap a small norm multiple, and exact integer descent to fold the multiplier to `1`.

**Where Cox's book begins — why `d = 5` breaks:**
Try replacing `3` by `5` at the prime `p = 3`:
* Does `-5` have a square root modulo `3`? **Yes!** `3 ∣ 1 ^ 2 + 5 * 1 ^ 2` (`1 ^ 2 ≡ -5 mod 3`),
  so `Root 5 3` holds.
* Is `3` of the form `x ^ 2 + 5 * y ^ 2`? **No!** If `y ≠ 0` then `x ^ 2 + 5 * y ^ 2 ≥ 5 > 3`,
  and `3` is not a square.

So for `d = 5`, it is not merely that Thue's bound `m < 6` leaves more multipliers to check:
the implication `Root 5 p → Rep 5 p` itself **fails** (`3` is instead represented by the second
inequivalent quadratic form `2 * x ^ 2 + 2 * x * y + 3 * y ^ 2` of the same discriminant `-20`).
Which arrow in the atlas just broke? The class number of `ℤ[√-5]` is `2`, not `1` — and that
is the opening question of David Cox's *Primes of the Form x² + ny²*.
"
