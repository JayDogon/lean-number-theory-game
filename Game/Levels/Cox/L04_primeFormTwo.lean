import Game.Levels.Cox.L03_halveTwoNorm

World "Cox"
Level 4
Title "Door 1: primes of the form x² + 2y²"

Introduction "
Assemble Door 1: a prime `p` is of the form `a ^ 2 + 2 * b ^ 2` if and only if `p = 2` or
`p ≡ 1, 3 mod 8`:

    Rep 2 p ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3

Both directions are self-contained:

* **Necessity (`→`, independent of Gauss's lemma):** If `p = 2`, done. Otherwise `p` is odd, so
  from `a ^ 2 + 2 * b ^ 2 = p` we see `a` must be odd. Enumerate `a % 8` (`int_emod_eight_cases`):
  every odd square is `1 mod 8`. Enumerate `b % 4` (`int_emod_four_cases`) — or `b % 8` — to
  see `(2 * b ^ 2) % 8` is either `0` or `2`. Adding modulo `8` forces `p % 8 ∈ {1, 3}`.
* **Sufficiency (`←`):** At `p = 2`, exhibit `(0, 1)`. For `p % 8 = 1 ∨ p % 8 = 3`, `p ≠ 2`,
  so `negTwoRoot` supplies `Root 2 p`. Then `smallMultiple` with `d = 2` yields `Q 2 a b = p * m`
  with `m = 1` or `m = 2`; `m = 1` wins immediately and `halveTwoNorm` folds `m = 2`!

(The standalone root-to-form step `Root 2 p → Rep 2 p` is also exported as the noncircular
corollary `twoFromRoot`.)
"

/-- **[Door 1]** A prime `p` has the form `x ^ 2 + 2 * y ^ 2` iff `p = 2` or `p % 8 ∈ {1, 3}`. -/
TheoremDoc NTGame.primeFormTwo as "primeFormTwo" in "Proved here"

namespace NTGame

/-- Classification of primes represented by `x ^ 2 + 2 * y ^ 2`. -/
Statement primeFormTwo (p : ℕ) (hp : p.Prime) :
    Rep 2 p ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3 := by
  Hint "Split the equivalence with `constructor`."
  constructor
  · Hint "For necessity (`Rep 2 {p} → …`), unpack `⟨a, b, hab⟩` and split `by_cases hp2 : {p} = 2`.
    When `{p} ≠ 2`, `{p}` is odd, so `a` is odd (`a ^ 2 % 8 = 1`) and `(2 * b ^ 2) % 8` is `0` or `2`.
    Combine with `int_add_emod` and `int_mul_emod`."
    Hint (hidden := true) "
    intro hrep
    obtain ⟨a, b, hab⟩ := hrep
    unfold Q at hab
    by_cases hp2 : {p} = 2
    · left; exact hp2
    · right
      have hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} {hp} hp2
      have ha2sq : a ^ 2 % 2 = 1 := by omega
      have haodd : a % 2 = 1 := by
        rw [int_sq_emod a 2] at ha2sq
        rcases int_emod_two_cases a with h0 | h1
        · rw [h0] at ha2sq; norm_num at ha2sq
        · exact h1
      have ha8 : a ^ 2 % 8 = 1 := by
        rw [int_sq_emod a 8]
        rcases int_emod_eight_cases a with h | h | h | h | h | h | h | h
        · omega
        · rw [h]; norm_num
        · omega
        · rw [h]; norm_num
        · omega
        · rw [h]; norm_num
        · omega
        · rw [h]; norm_num
      have hb8 : (2 * b ^ 2) % 8 = 0 ∨ (2 * b ^ 2) % 8 = 2 := by
        rw [int_mul_emod 2 (b ^ 2) 8, int_sq_emod b 8]
        rcases int_emod_eight_cases b with h | h | h | h | h | h | h | h
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
      have hp8 : ({p} : ℤ) % 8 = (a ^ 2 % 8 + (2 * b ^ 2) % 8) % 8 := by
        rw [← hab, int_add_emod]
      rcases hb8 with hb0 | hb2
      · rw [ha8, hb0] at hp8; left; omega
      · rw [ha8, hb2] at hp8; right; omega"
    intro hrep
    obtain ⟨a, b, hab⟩ := hrep
    unfold Q at hab
    by_cases hp2 : p = 2
    · left
      exact hp2
    · right
      have hodd : p % 2 = 1 := prime_odd_of_ne_two p hp hp2
      have ha2sq : a ^ 2 % 2 = 1 := by omega
      have haodd : a % 2 = 1 := by
        rw [int_sq_emod a 2] at ha2sq
        rcases int_emod_two_cases a with h0 | h1
        · rw [h0] at ha2sq
          norm_num at ha2sq
        · exact h1
      have ha8 : a ^ 2 % 8 = 1 := by
        rw [int_sq_emod a 8]
        rcases int_emod_eight_cases a with h | h | h | h | h | h | h | h
        · omega
        · rw [h]; norm_num
        · omega
        · rw [h]; norm_num
        · omega
        · rw [h]; norm_num
        · omega
        · rw [h]; norm_num
      have hb8 : (2 * b ^ 2) % 8 = 0 ∨ (2 * b ^ 2) % 8 = 2 := by
        rw [int_mul_emod 2 (b ^ 2) 8, int_sq_emod b 8]
        rcases int_emod_eight_cases b with h | h | h | h | h | h | h | h
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
      have hp8 : (p : ℤ) % 8 = (a ^ 2 % 8 + (2 * b ^ 2) % 8) % 8 := by
        rw [← hab, int_add_emod]
      rcases hb8 with hb0 | hb2
      · rw [ha8, hb0] at hp8
        left
        omega
      · rw [ha8, hb2] at hp8
        right
        omega
  · Hint "For sufficiency, handle `{p} = 2` with witnesses `(0, 1)`. For `{p} % 8 = 1 ∨ {p} % 8 = 3`,
    get `Root 2 {p}` from `negTwoRoot`, apply `smallMultiple {p} {hp} 2`, and split `m = 1` vs
    `m = 2` (using `halveTwoNorm` for `m = 2`)."
    Hint (hidden := true) "
    intro h
    rcases h with hp2 | h13
    · refine ⟨0, 1, ?_⟩
      unfold Q
      rw [hp2]
      norm_num
    · have hp2 : {p} ≠ 2 := by omega
      have hroot : Root 2 {p} := (negTwoRoot {p} {hp} hp2).mpr h13
      obtain ⟨a, b, m, hm0, hm3, hQ⟩ := smallMultiple {p} {hp} 2 (by omega) hroot
      by_cases hm1 : m = 1
      · exact ⟨a, b, by rw [hQ, hm1]; ring⟩
      · have hm2 : m = 2 := by omega
        have h2 : Q 2 a b = 2 * ({p} : ℤ) := by rw [hQ, hm2]; ring
        exact halveTwoNorm ({p} : ℤ) a b h2"
    intro h
    rcases h with hp2 | h13
    · refine ⟨0, 1, ?_⟩
      unfold Q
      rw [hp2]
      norm_num
    · have hp2 : p ≠ 2 := by omega
      have hroot : Root 2 p := (negTwoRoot p hp hp2).mpr h13
      obtain ⟨a, b, m, hm0, hm3, hQ⟩ := smallMultiple p hp 2 (by omega) hroot
      by_cases hm1 : m = 1
      · exact ⟨a, b, by rw [hQ, hm1]; ring⟩
      · have hm2 : m = 2 := by omega
        have h2 : Q 2 a b = 2 * (p : ℤ) := by rw [hQ, hm2]; ring
        exact halveTwoNorm (p : ℤ) a b h2

end NTGame

Conclusion "
Door 1 is open:

    Rep 2 p ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3

Reciprocity (`countNegTwo` + `negTwoRoot`) gave the root; Thue's box (`smallMultiple`) bounded
the multiplier to `{1, 2}`; exact descent (`halveTwoNorm`) cleared `m = 2`; and pure mod-`8`
arithmetic proved necessity without Gauss's lemma.

Now turn to Door 2: primes of the form `x ^ 2 + 3 * y ^ 2`.
"

NewTheorem NTGame.int_emod_eight_cases NTGame.int_mul_emod
