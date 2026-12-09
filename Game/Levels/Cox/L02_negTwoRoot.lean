import Game.Levels.Cox.L01_countNegTwo

World "Cox"
Level 2
Title "Square roots of −2 modulo p"

Introduction "
Now plug `countNegTwo` into **Gauss's lemma** (`gauss_lemma_count`, labelled *Library*):
for any odd prime `p` and `(a : ZMod p) ≠ 0`,

    legendreSym p a = (-1 : ℤ) ^ Count p a

and `legendreSym_eq_one_iff` says `legendreSym p a = 1 ↔ IsSquare (a : ZMod p)`.

First show `((-2 : ℤ) : ZMod p) ≠ 0` from `two_ne_zero_zmod p hp2`. Then Gauss's lemma and
`countNegTwo` yield

    legendreSym p (-2) = (-1 : ℤ) ^ ((p / 2) / 2)

For an odd prime `p`, write `p = 8 * t + r` with `r ∈ {1, 3, 5, 7}`:
* If `r = 1` or `r = 3`, then `(p / 2) / 2 = 2 * t` is **even**, so `(-1) ^ (2 * t) = 1`
  (`neg_one_pow_even`).
* If `r = 5` or `r = 7`, then `(p / 2) / 2 = 2 * t + 1` is **odd**, so `(-1) ^ (2 * t + 1) = -1`
  (`neg_one_pow_odd`).

Use `isSquare_iff_sq` to translate between `IsSquare ((-2 : ℤ) : ZMod p)` and `Root 2 p`.
"

/-- **[Reciprocity]** For an odd prime `p`, `Root 2 p ↔ p % 8 = 1 ∨ p % 8 = 3`. -/
TheoremDoc NTGame.negTwoRoot as "negTwoRoot" in "Proved here"

namespace NTGame

/-- For an odd prime `p`, `-2` is a square modulo `p` iff `p % 8 = 1` or `p % 8 = 3`. -/
Statement negTwoRoot (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Root 2 p ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  Hint "Install `letI : Fact {p}.Prime := ⟨{hp}⟩`, get `{p} % 2 = 1` from `prime_odd_of_ne_two`,
  and prove `h0 : ((-2 : ℤ) : ZMod {p}) ≠ 0` from `two_ne_zero_zmod {p} {hp2}`."
  letI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := prime_odd_of_ne_two p hp hp2
  have h0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    apply two_ne_zero_zmod p hp2
    have hneg : -((-2 : ℤ) : ZMod p) = (2 : ZMod p) := by push_cast; ring
    rw [← hneg, h]
    ring
  Hint "Apply `gauss_lemma_count {p} {hp2} (-2) h0` and rewrite with `countNegTwo {p} {hp2}`."
  have hleg : legendreSym p (-2) = (-1 : ℤ) ^ ((p / 2) / 2) := by
    rw [gauss_lemma_count p hp2 (-2) h0, countNegTwo p hp2]
  have hroot_iff : Root 2 p ↔ legendreSym p (-2) = 1 := by
    rw [legendreSym_eq_one_iff p (-2) h0, isSquare_iff_sq]
    unfold Root
    have hcast : ((-2 : ℤ) : ZMod p) = -((2 : ℤ) : ZMod p) := by push_cast; ring
    rw [hcast]
  Hint "Rewrite the goal with `hroot_iff` and `hleg`, then split `↔` with `constructor`. Compare
  `({p} / 2) / 2` with `2 * ({p} / 8)` or `2 * ({p} / 8) + 1` using `neg_one_pow_even` and
  `neg_one_pow_odd`."
  Hint (hidden := true) "
  rw [hroot_iff, hleg]
  constructor
  · intro h1
    by_cases h13 : {p} % 8 = 1 ∨ {p} % 8 = 3
    · exact h13
    · exfalso
      have he : ({p} / 2) / 2 = 2 * ({p} / 8) + 1 := by omega
      rw [he, neg_one_pow_odd] at h1
      omega
  · intro h13
    have he : ({p} / 2) / 2 = 2 * ({p} / 8) := by omega
    rw [he, neg_one_pow_even]"
  rw [hroot_iff, hleg]
  constructor
  · intro h1
    by_cases h13 : p % 8 = 1 ∨ p % 8 = 3
    · exact h13
    · exfalso
      have he : (p / 2) / 2 = 2 * (p / 8) + 1 := by omega
      rw [he, neg_one_pow_odd] at h1
      omega
  · intro h13
    have he : (p / 2) / 2 = 2 * (p / 8) := by omega
    rw [he, neg_one_pow_even]

end NTGame

Conclusion "
Lock 1 of Door 1 is open: for odd primes, `-2` is a square modulo `p` iff `p ≡ 1` or `3 mod 8`,
proved straight from Gauss's lemma without citing a supplementary reciprocity table.

Next is Lock 2 (**descent**): when `smallMultiple` hands us `a ^ 2 + 2 * b ^ 2 = 2 * p`, how do
we fold the multiplier `2` down to `1`?
"

NewDefinition legendreSym IsSquare
NewTheorem NTGame.gauss_lemma_count NTGame.legendreSym_eq_one_iff
  NTGame.isSquare_iff_sq NTGame.neg_one_pow_even
