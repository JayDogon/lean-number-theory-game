import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-! # `NTGame.Lib.GaussTools`: Gauss's lemma, Legendre symbol interface, and residue helpers.

Support module for World 9 (`Cox`). Every theorem here is a generic **Library** card matching
the contract in `design-2026-12-07.md`:
* `Count p a`: cardinality of `{j ∈ [1, p/2] | p/2 < (a * j : ZMod p).val}`.
* Generic Gauss's lemma (`gauss_lemma_count`) and Legendre-1 ↔ `IsSquare` (`legendreSym_eq_one_iff`).
* Interval-count wrapper (`card_filter_Ico_iff`) taking a pointwise iff (the player finds the cutoff).
* Least representative of `-(t : ZMod p)` for `1 ≤ t < p` (`val_neg_natCast`).
* Generic sign-power, zero-product, and small-modulus (`2, 3, 8`) residue cards.

No supplementary quadratic reciprocity law (`-2` or `-3`) and no level conclusion is supplied here.
-/

namespace NTGame

/-- The positive half-system elements `{1, …, p / 2}` sent into the upper half `(p / 2, p)` by
multiplication by `a` modulo `p`. -/
def Count (p : ℕ) [Fact p.Prime] (a : ℤ) : ℕ :=
  ((Finset.Ico 1 (p / 2 + 1)).filter fun j : ℕ =>
    p / 2 < ((a : ZMod p) * (j : ZMod p)).val).card

/-- **Library (interval count).** If `L ≤ H` and `B j ↔ j ≤ L` on `[1, H]`, then the number of
elements in `{1, …, H}` satisfying `B` is `L`. -/
theorem card_filter_Ico_iff (H L : ℕ) (hL : L ≤ H) (B : ℕ → Prop) [DecidablePred B]
    (h : ∀ j, 1 ≤ j → j ≤ H → (B j ↔ j ≤ L)) :
    ((Finset.Ico 1 (H + 1)).filter B).card = L := by
  have : (Finset.Ico 1 (H + 1)).filter B = Finset.Ico 1 (L + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hb⟩
      exact ⟨h1, by have := (h j h1 (by omega)).1 hb; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by omega⟩, (h j h1 (by omega)).2 (by omega)⟩
  rw [this, Nat.card_Ico]
  omega

/-- **Library (least negative representative).** For prime `p` and `1 ≤ t < p`, the canonical
representative `(-(t : ZMod p)).val` is `p - t`. -/
theorem val_neg_natCast (p : ℕ) [Fact p.Prime] (t : ℕ) (h1 : 1 ≤ t) (h2 : t < p) :
    (-(t : ZMod p)).val = p - t := by
  rw [ZMod.neg_val, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  have hne : (t : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  simp [hne]

/-- **Library (Gauss's lemma).** For an odd prime `p` and `a : ℤ` nonzero modulo `p`,
the Legendre symbol equals `(-1) ^ Count p a`. -/
theorem gauss_lemma_count (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1 : ℤ) ^ Count p a := by
  have hg := ZMod.gauss_lemma (p := p) (a := a) hp2 ha
  unfold Count
  convert hg using 2

/-- **Library (Legendre symbol = 1 ↔ square).** For prime `p` and `a : ℤ` nonzero modulo `p`,
`legendreSym p a = 1` iff `(a : ZMod p)` is a square. -/
theorem legendreSym_eq_one_iff (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = 1 ↔ IsSquare (a : ZMod p) :=
  legendreSym.eq_one_iff p ha

/-- Converting `IsSquare` (`∃ r, a = r * r`) to an explicit square (`∃ r, r ^ 2 = a`). -/
theorem isSquare_iff_sq {R : Type*} [CommRing R] (a : R) :
    IsSquare a ↔ ∃ r : R, r ^ 2 = a := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr, pow_two]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [← hr, pow_two]⟩

/-- An even power of `-1` in `ℤ` is `1`. -/
theorem neg_one_pow_even (k : ℕ) : (-1 : ℤ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

/-- In the field `ZMod p` (`p` prime), a product is zero iff one of the factors is zero. -/
theorem zmod_mul_eq_zero_iff (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    x * y = 0 ↔ x = 0 ∨ y = 0 :=
  mul_eq_zero

/-- Every integer has remainder `0` or `1` modulo `2`. -/
theorem int_emod_two_cases (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by
  omega

/-- Every integer has remainder `0`, `1`, or `2` modulo `3`. -/
theorem int_emod_three_cases (x : ℤ) : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
  omega

/-- Every integer has remainder `0, 1, 2, 3, 4, 5, 6`, or `7` modulo `8`. -/
theorem int_emod_eight_cases (x : ℤ) :
    x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by
  omega

/-- Multiplication commutes with taking remainder modulo `m` on `ℤ`. -/
theorem int_mul_emod (x y m : ℤ) : (x * y) % m = (x % m * (y % m)) % m :=
  Int.mul_emod x y m

end NTGame
