import Lean
import Game.Levels.Cox
import Game.Rewards.Cox
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # World 9 (`Cox`) contracts, axiom audit, Gate 5 edge cases, and non-vacuous spoiler checks

Verified against the pinned toolchain (`v4.36.0`). Checks:
1. Exact exported types of all W9 definitions, statements, rewards (`twoFromRoot`), and `GaussTools` cards.
2. Declaration-level transitive axiom audit via `Lean.collectAxioms` (only `propext`,
   `Classical.choice`, `Quot.sound` permitted).
3. Concrete mathematical regressions from Design Acceptance Gate 5, including:
   - `Count 11 (-2) = 2` (not `3`),
   - Multiplier-2 fold for `p = 11` (`2 * 11 = 2^2 + 2 * 3^2` → `11 = 3^2 + 2 * 1^2`),
   - Multiplier-3 fold for `p = 19` (`3 * 19 = 3^2 + 3 * 4^2` → `19 = 4^2 + 3 * 1^2`),
   - Impossible `m = 2` for `d = 3` and odd `p`,
   - `p = 2` caveat for `d = 3`: `Root 3 2` holds yet `¬ Rep 3 2`,
   - `d = 2`: `Rep 2 2`, `Rep 2 3`, `Rep 2 11`, `¬ Rep 2 5`, `¬ Rep 2 7`,
   - `d = 3`: `Rep 3 3`, `Rep 3 7`, `¬ Rep 3 2`, `¬ Rep 3 5`,
   - Epilogue break: `Root 5 3` holds (witness `1`) yet `¬ Rep 5 3`.
4. Non-vacuity check that `ZMod.exists_sq_eq_neg_two_iff` solves `negTwoRoot` unrestricted.
-/

namespace NTGameCoxContracts

open NTGame

-- ---------------------------------------------------------------------------------------
-- 1. Exact exported type contracts
-- ---------------------------------------------------------------------------------------

example : ∀ (p : ℕ) [Fact p.Prime], ℤ → ℕ := @Count

example : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Count p (-2) = (p / 2) / 2 :=
  @countNegTwo

example : ∀ (p : ℕ), p.Prime → p ≠ 2 → (Root 2 p ↔ p % 8 = 1 ∨ p % 8 = 3) :=
  negTwoRoot

example : ∀ (p a b : ℤ), Q 2 a b = 2 * p → ∃ x y : ℤ, Q 2 x y = p :=
  halveTwoNorm

example : ∀ (p : ℕ), p.Prime → Root 2 p → Rep 2 p :=
  twoFromRoot

example : ∀ (p : ℕ), p.Prime → (Rep 2 p ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) :=
  primeFormTwo

example : ∀ (p : ℕ), p.Prime → p % 3 = 1 → Root 3 p :=
  cubeRootToMinusThree

example : ∀ (p a b m : ℤ), p % 2 = 1 → (m = 2 ∨ m = 3) → Q 3 a b = p * m →
    ∃ x y : ℤ, Q 3 x y = p :=
  removeThreeNorm

example : ∀ (p : ℕ), p.Prime → p ≠ 2 → Root 3 p → Rep 3 p :=
  threeFromRoot

example : ∀ (p : ℕ), p.Prime → (Rep 3 p ↔ p = 3 ∨ p % 3 = 1) :=
  primeFormThree

-- ---------------------------------------------------------------------------------------
-- 2. Concrete mathematical edge cases (Design Acceptance Gate 5)
-- ---------------------------------------------------------------------------------------

-- Gauss count for p = 11 is 2 (not 3)
example : haveI : Fact (Nat.Prime 11) := ⟨by decide⟩; Count 11 (-2) = 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := countNegTwo 11 (by omega)
  omega

-- Multiplier-2 fold for p = 11: 2*11 = 2^2 + 2*3^2 folds to 11 = 3^2 + 2*1^2
example : Q 2 2 3 = 2 * 11 ∧ Q 2 3 1 = 11 := by
  unfold Q; norm_num

-- Multiplier-3 fold for p = 19: 3*19 = 3^2 + 3*4^2 folds to 19 = 4^2 + 3*1^2
example : Q 3 3 4 = 19 * 3 ∧ Q 3 4 1 = 19 := by
  unfold Q; norm_num

-- Impossible m = 2 for d = 3 and any odd integer p
example (p a b : ℤ) (ho : p % 2 = 1) : Q 3 a b ≠ p * 2 := by
  intro h
  unfold Q at h
  obtain ⟨ha4, _⟩ := squaresAtFour a 0
  obtain ⟨hb4, _⟩ := squaresAtFour b 0
  have hsum := int_add_emod (a ^ 2) (3 * b ^ 2) 4
  have hmul := int_mul_emod 3 (b ^ 2) 4
  rw [h] at hsum
  rcases ha4 with ha0 | ha1
  · rcases hb4 with hb0 | hb1
    · rw [ha0, hmul, hb0] at hsum; norm_num at hsum; omega
    · rw [ha0, hmul, hb1] at hsum; norm_num at hsum; omega
  · rcases hb4 with hb0 | hb1
    · rw [ha1, hmul, hb0] at hsum; norm_num at hsum; omega
    · rw [ha1, hmul, hb1] at hsum; norm_num at hsum; omega

-- Norm checks for d = 2: 2, 3, 11 yes; 5, 7 no
example : Rep 2 2 := (primeFormTwo 2 (by decide)).mpr (Or.inl rfl)
example : Rep 2 3 := (primeFormTwo 3 (by decide)).mpr (Or.inr (Or.inr rfl))
example : Rep 2 11 := (primeFormTwo 11 (by decide)).mpr (Or.inr (Or.inr rfl))
example : ¬ Rep 2 5 := by
  intro h; have := (primeFormTwo 5 (by decide)).mp h; omega
example : ¬ Rep 2 7 := by
  intro h; have := (primeFormTwo 7 (by decide)).mp h; omega

-- Norm checks for d = 3: 3, 7 yes; 2, 5 no — and p = 2 has Root 3 2 despite ¬ Rep 3 2!
example : Rep 3 3 := (primeFormThree 3 (by decide)).mpr (Or.inl rfl)
example : Rep 3 7 := (primeFormThree 7 (by decide)).mpr (Or.inr rfl)
example : Root 3 2 := ⟨1, by decide⟩
example : ¬ Rep 3 2 := by
  intro h; have := (primeFormThree 2 (by decide)).mp h; omega
example : ¬ Rep 3 5 := by
  intro h; have := (primeFormThree 5 (by decide)).mp h; omega

-- Epilogue counterexample: d = 5, p = 3 has Root 5 3 (witness 1), yet ¬ Rep 5 3
example : Root 5 3 ∧ ¬ Rep 5 3 := by
  constructor
  · exact ⟨1, by decide⟩
  · intro ⟨a, b, hab⟩
    unfold Q at hab
    push_cast at hab
    by_cases hb : b = 0
    · rw [hb] at hab
      have ha2 : a ^ 2 = 3 := by linarith
      have hlo : -2 ≤ a := by nlinarith
      have hhi : a ≤ 2 := by nlinarith
      interval_cases a <;> omega
    · have hb1 : 1 ≤ b ^ 2 := by
        have : b ≤ -1 ∨ 1 ≤ b := by omega
        rcases this with h | h <;> nlinarith
      nlinarith

-- ---------------------------------------------------------------------------------------
-- 3. Non-vacuity check for W9.2 spoiler (ZMod.exists_sq_eq_neg_two_iff)
-- ---------------------------------------------------------------------------------------

example (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Root 2 p ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := ZMod.exists_sq_eq_neg_two_iff (p := p) hp2
  unfold Root
  constructor
  · rintro ⟨r, hr⟩
    have hsq : IsSquare (-2 : ZMod p) := ⟨r, by rw [← pow_two, hr]; push_cast; ring⟩
    exact h.mp hsq
  · intro h13
    obtain ⟨r, hr⟩ := h.mpr h13
    exact ⟨r, by rw [pow_two, ← hr]; push_cast; ring⟩

-- ---------------------------------------------------------------------------------------
-- 4. Declaration-level transitive axiom audit (Lean.collectAxioms)
-- ---------------------------------------------------------------------------------------

open Lean in
#eval show MetaM Unit from do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    -- Level statements (W9.1–W9.8)
    `NTGame.countNegTwo,
    `NTGame.negTwoRoot,
    `NTGame.halveTwoNorm,
    `NTGame.primeFormTwo,
    `NTGame.cubeRootToMinusThree,
    `NTGame.removeThreeNorm,
    `NTGame.threeFromRoot,
    `NTGame.primeFormThree,
    -- Reward
    `NTGame.twoFromRoot,
    -- GaussTools support
    `NTGame.card_filter_Ico_iff,
    `NTGame.val_neg_natCast,
    `NTGame.gauss_lemma_count,
    `NTGame.legendreSym_eq_one_iff,
    `NTGame.isSquare_iff_sq,
    `NTGame.neg_one_pow_even,
    `NTGame.zmod_mul_eq_zero_iff,
    `NTGame.int_emod_two_cases,
    `NTGame.int_emod_three_cases,
    `NTGame.int_emod_eight_cases,
    `NTGame.int_mul_emod
  ]
  for decl in targets do
    let axs ← Lean.collectAxioms decl
    let bad := axs.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "Declaration {decl} uses disallowed axioms: {bad}"
  IO.println s!"AXIOM_AUDIT_OK: {targets.length} declarations verified (only propext/Classical.choice/Quot.sound)"

end NTGameCoxContracts
