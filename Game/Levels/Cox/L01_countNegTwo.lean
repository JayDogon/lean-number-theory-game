import Game.Levels.Lattice
import Game.Doc.CoxCards

World "Cox"
Level 1
Title "Gauss's upper-half count for −2"

Introduction "
Welcome to **Cox's two doors**: classifying which primes have the form `x ^ 2 + 2 * y ^ 2`
and which have the form `x ^ 2 + 3 * y ^ 2`.

Every door has **two locks** (marked in the inventory):
* **Reciprocity** — determine when `-d` has a square root modulo `p` (`Root d p`).
* **Descent** — fold the small norm multiple `Q d a b = p * m` from `smallMultiple` down to
  `m = 1`.

We open the first lock for `d = 2` via **Gauss's lemma**. For an odd prime `p` (`[Fact p.Prime]`,
`hp2 : p ≠ 2`), `Count p a` counts how many elements `j ∈ {1, …, p / 2}` satisfy

    p / 2 < ((a : ZMod p) * (j : ZMod p)).val

For `a = -2`, put `h = p / 2` (so `p = 2 * h + 1`). When `1 ≤ j ≤ h`, we have `1 ≤ 2 * j < p`,
so the least residue of `-2 * j` modulo `p` is **exactly** `p - 2 * j` (`val_neg_natCast`).
That exceeds `h` iff `2 * j ≤ h`, i.e. `j ≤ h / 2`.

Check `p = 11` (`h = 5`): multiplying `{1, 2, 3, 4, 5}` by `-2` gives residues `{9, 7, 5, 3, 1}`,
and **2** of them (`9, 7`, from `j = 1, 2`) exceed `5` — not `3`.

Unfold `Count`, apply `card_filter_Ico_iff (p / 2) ((p / 2) / 2)` with the cutoff you just
found, compute the least residue via `val_neg_natCast`, and let `omega` prove the pointwise iff.
"

/-- **[Reciprocity]** For every odd prime `p`, `Count p (-2) = (p / 2) / 2`. -/
TheoremDoc NTGame.countNegTwo as "countNegTwo" in "Proved here"

namespace NTGame

/-- Gauss's upper-half count for `a = -2` and odd prime `p` is `(p / 2) / 2`. -/
Statement countNegTwo (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Count p (-2) = (p / 2) / 2 := by
  Hint "Extract primality and oddness: `have hp : {p}.Prime := fact_prime {p}` and
  `have hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} hp {hp2}`."
  have hp : p.Prime := fact_prime p
  have hodd : p % 2 = 1 := prime_odd_of_ne_two p hp hp2
  Hint "Unfold `Count` and apply `card_filter_Ico_iff ({p} / 2) (({p} / 2) / 2) (by omega)`."
  unfold Count
  apply card_filter_Ico_iff (p / 2) ((p / 2) / 2) (by omega)
  Hint "Introduce `j` and its bounds `hj1 : 1 ≤ j`, `hj2 : j ≤ {p} / 2`. Rewrite
  `((-2 : ℤ) : ZMod {p}) * (j : ZMod {p})` as `-((2 * j : ℕ) : ZMod {p})`, apply
  `val_neg_natCast`, and finish the equivalence with `omega`."
  Hint (hidden := true) "
  intro j hj1 hj2
  have hmul : ((-2 : ℤ) : ZMod {p}) * (j : ZMod {p}) = -((2 * j : ℕ) : ZMod {p}) := by
    push_cast; ring
  have hval : (((-2 : ℤ) : ZMod {p}) * (j : ZMod {p})).val = {p} - 2 * j := by
    rw [hmul, val_neg_natCast {p} (2 * j) (by omega) (by omega)]
  rw [hval]
  omega"
  intro j hj1 hj2
  have hmul : ((-2 : ℤ) : ZMod p) * (j : ZMod p) = -((2 * j : ℕ) : ZMod p) := by
    push_cast
    ring
  have hval : (((-2 : ℤ) : ZMod p) * (j : ZMod p)).val = p - 2 * j := by
    rw [hmul, val_neg_natCast p (2 * j) (by omega) (by omega)]
  rw [hval]
  omega

end NTGame

Conclusion "
You found the exact Gauss count for `-2`: `Count p (-2) = (p / 2) / 2 = p / 4`.
Notice that `p / 4` is even when `p ≡ 1, 3 mod 8` and odd when `p ≡ 5, 7 mod 8` — which is
about to decide whether `-2` is a square modulo `p`.
"

NewDefinition NTGame.Count
NewTheorem NTGame.card_filter_Ico_iff NTGame.val_neg_natCast
