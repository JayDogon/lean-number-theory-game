import GameApi
import Game.Lib.GaussTools

/-! # `Game.Doc.CoxCards`: world-local documentation cards for W9 (`Cox`).

Documents definitions and **Library** theorems introduced in World 9 (`Cox's two doors`).
Explicitly marks the two locks of each door: **Reciprocity** (finding the modular root) and
**Descent** (removing the small norm multiplier). Never duplicates global docs or W2–W8 docs.
-/

/-! ### Definitions introduced in W9 -/

/--
**Gauss upper-half count (`Count p a`).** [Reciprocity] For a prime `p` (`[Fact p.Prime]`) and
an integer `a`,

    Count p a := ({j ∈ Finset.Ico 1 (p / 2 + 1) | p / 2 < ((a : ZMod p) * (j : ZMod p)).val}).card

the number of elements in the positive half-system `{1, …, p / 2}` whose multiple by `a`
lands in the upper half `(p / 2, p)` modulo `p`.

**Example.** For `p = 11` (`p / 2 = 5`) and `a = -2`, multiplying `{1, 2, 3, 4, 5}` by `-2`
gives residues `{9, 7, 5, 3, 1}`; exactly `2` of them (`9, 7`) exceed `5`, so
`Count 11 (-2) = 2`.
-/
DefinitionDoc NTGame.Count as "Count" in "Clock"

/--
**Legendre symbol (`legendreSym p a`).** [Reciprocity] An **integer-valued** character for an
odd prime `p`:
* `0` if `p ∣ a`,
* `1` if `a` is a nonzero square modulo `p`,
* `-1` if `a` is a nonsquare modulo `p`.

**Example.** `legendreSym 7 2 = 1` (since `3 ^ 2 ≡ 2 mod 7`), while `legendreSym 7 3 = -1`.
-/
DefinitionDoc legendreSym as "legendreSym" in "Clock"

/--
**Square predicate (`IsSquare a`).** `IsSquare a` means `∃ r, a = r * r`. Convert between
`IsSquare a` and `∃ r, r ^ 2 = a` using `isSquare_iff_sq`.

**Example.** In `ZMod 11`, `IsSquare (-2 : ZMod 11)` holds because `3 ^ 2 = 9 = -2`.
-/
DefinitionDoc IsSquare as "IsSquare" in "Clock"

/-! ### Library theorems — W9.1 (`countNegTwo`) -/

/--
**Library (interval count).** [Reciprocity]
`card_filter_Ico_iff H L (hL : L ≤ H) B (h : ∀ j, 1 ≤ j → j ≤ H → (B j ↔ j ≤ L))` proves
`((Finset.Ico 1 (H + 1)).filter B).card = L`. Supply the cutoff `L` and prove the pointwise
equivalence `B j ↔ j ≤ L` on `[1, H]`.

**Example.** Counting `j ∈ {1, …, 5}` with `2 * j ≤ 5` gives `L = 2`.
-/
TheoremDoc NTGame.card_filter_Ico_iff as "card_filter_Ico_iff" in "Library"

/--
**Library (least negative representative).** [Reciprocity]
`val_neg_natCast p t (h1 : 1 ≤ t) (h2 : t < p) : (-(t : ZMod p)).val = p - t`.
For any `1 ≤ t < p`, the canonical representative in `{0, …, p - 1}` of `-t mod p` is `p - t`.

**Example.** In `ZMod 11`, `(-(4 : ZMod 11)).val = 7`.
-/
TheoremDoc NTGame.val_neg_natCast as "val_neg_natCast" in "Library"

/-! ### Library theorems — W9.2 (`negTwoRoot`) -/

/--
**Library (Gauss's lemma).** [Reciprocity]
`gauss_lemma_count p hp2 a ha : legendreSym p a = (-1 : ℤ) ^ Count p a` for odd prime `p`
and `(a : ZMod p) ≠ 0`. Pairing nonzero residues with their negatives shows multiplication by
`a` permutes the pairs, contributing one minus sign per element sent into the upper half.

**Example.** For `p = 11, a = -2`, `Count 11 (-2) = 2`, so `legendreSym 11 (-2) = (-1)^2 = 1`.
-/
TheoremDoc NTGame.gauss_lemma_count as "gauss_lemma_count" in "Library"

/--
**Library (Legendre = 1 ↔ square).** [Reciprocity]
`legendreSym_eq_one_iff p a ha : legendreSym p a = 1 ↔ IsSquare (a : ZMod p)` for prime `p`
and `(a : ZMod p) ≠ 0`.

**Example.** Once `legendreSym p (-2) = 1`, this card yields `IsSquare ((-2 : ℤ) : ZMod p)`.
-/
TheoremDoc NTGame.legendreSym_eq_one_iff as "legendreSym_eq_one_iff" in "Library"

/--
**Library.** `isSquare_iff_sq a : IsSquare a ↔ ∃ r, r ^ 2 = a`: translates between
`IsSquare` (`r * r`) and an explicit square (`r ^ 2`, as used in `Root`).

**Example.** `(isSquare_iff_sq ((-2 : ℤ) : ZMod p)).mp hsq` yields `∃ r, r ^ 2 = -2`.
-/
TheoremDoc NTGame.isSquare_iff_sq as "isSquare_iff_sq" in "Library"

/--
**Library.** `neg_one_pow_even k : (-1 : ℤ) ^ (2 * k) = 1`: any even power of `-1` is `1`.

**Example.** When `n = 2 * t`, `rw [hn, neg_one_pow_even]` simplifies `(-1 : ℤ) ^ n` to `1`.
-/
TheoremDoc NTGame.neg_one_pow_even as "neg_one_pow_even" in "Library"

/-! ### Library theorems — W9.3–W9.8 (Descent & Residue tables) -/

/--
**Library.** `int_emod_two_cases x : x % 2 = 0 ∨ x % 2 = 1`: splits any integer into even or
odd modulo `2`.

**Example.** `rcases int_emod_two_cases a with ha | ha` splits `a % 2` into `0` and `1`.
-/
TheoremDoc NTGame.int_emod_two_cases as "int_emod_two_cases" in "Library"

/--
**Library.** `int_emod_eight_cases x : x % 8 = 0 ∨ … ∨ x % 8 = 7`: enumerates the eight
residue classes of an integer modulo `8`.

**Example.** `rcases int_emod_eight_cases a with h | h | h | h | h | h | h | h`.
-/
TheoremDoc NTGame.int_emod_eight_cases as "int_emod_eight_cases" in "Library"

/--
**Library.** `int_mul_emod x y m : (x * y) % m = (x % m * (y % m)) % m`: remainder of a
product modulo `m` on `ℤ`.

**Example.** `rw [int_mul_emod 2 (b ^ 2) 8]` reduces `(2 * b ^ 2) % 8` to `(2 % 8 * (b ^ 2 % 8)) % 8`.
-/
TheoremDoc NTGame.int_mul_emod as "int_mul_emod" in "Library"

/--
**Library.** `zmod_mul_eq_zero_iff p x y : x * y = 0 ↔ x = 0 ∨ y = 0` in the field `ZMod p`
(`[Fact p.Prime]`).

**Example.** From `(w - 1) * (w ^ 2 + w + 1) = 0`, `(zmod_mul_eq_zero_iff p _ _).mp h` gives
`w - 1 = 0 ∨ w ^ 2 + w + 1 = 0`.
-/
TheoremDoc NTGame.zmod_mul_eq_zero_iff as "zmod_mul_eq_zero_iff" in "Library"

/--
**Library.** `int_emod_three_cases x : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2`: enumerates the
three residue classes of an integer modulo `3`.

**Example.** `rcases int_emod_three_cases a with ha | ha | ha` splits `a % 3` into `0, 1, 2`.
-/
TheoremDoc NTGame.int_emod_three_cases as "int_emod_three_cases" in "Library"
