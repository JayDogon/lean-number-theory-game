import Lean
import Game.Levels.Triples
import Game.Rewards.Triples
import Mathlib.NumberTheory.PythagoreanTriples

/-! # World 7 (`Triples`) contracts, axiom audit, edge cases, and non-vacuous spoiler checks

Verified against the pinned toolchain (`v4.36.0`). Checks:
1. Exact exported types of all W7 definitions, statements, rewards, and support lemmas.
2. Declaration-level transitive axiom audit via `Lean.collectAxioms` (only `propext`,
   `Classical.choice`, `Quot.sound` permitted; fails on `sorryAx`, custom axioms, or
   `Lean.ofReduceBool`).
3. Concrete mathematical edge cases from design Acceptance Gate 5.
4. Unrestricted non-vacuity checks confirming that key Mathlib spoilers actually close the
   targets when not blocked by the guided policy.
-/

namespace NTGameTriplesContracts

open NTGame

-- ---------------------------------------------------------------------------------------
-- 1. Exact exported type contracts
-- ---------------------------------------------------------------------------------------

example : (ℤ → ℤ → ℤ → ℤ) := Q
example : (ℤ → ℕ → Prop) := Rep
example : (ℕ → ℕ → ℕ → Prop) := T
example : (ℕ → ℕ → Prop) := Params
example : (ℕ → ℕ → ℕ → ℕ → Prop) := Legs

example : ∀ (x y : ℤ), (x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧ (x ^ 2 + y ^ 2) % 4 ≠ 3 :=
  squaresAtFour

example : ∀ (x y z : ℕ), T x y z → x % 2 ≠ y % 2 ∧ z % 2 = 1 :=
  oppositeLegs

example : ∀ (x y z : ℕ), 0 < x → 0 < y → T x y z → x % 2 = 1 →
    ∃ A B c : ℕ, 0 < B ∧ B < A ∧ z = A + B ∧ x = A - B ∧ y = 2 * c ∧
      A * B = c ^ 2 ∧ A.Coprime B :=
  splitHalves

example : ∀ (A B c : ℕ), 0 < A → 0 < B → A.Coprime B → A * B = c ^ 2 →
    ∃ m k : ℕ, A = m ^ 2 ∧ B = k ^ 2 :=
  splitSquare

example : ∀ (x y z : ℕ), 0 < x → 0 < y → T x y z → x % 2 = 1 →
    ∃ m k, Params m k ∧ z = m ^ 2 + k ^ 2 ∧ x = m ^ 2 - k ^ 2 ∧ y = 2 * m * k :=
  readParameters

example : ∀ (m k : ℕ), Params m k → T (m ^ 2 - k ^ 2) (2 * m * k) (m ^ 2 + k ^ 2) :=
  makeTriangle

example : ∀ (d a b c e : ℤ), Q d a b * Q d c e = Q d (a * c - d * b * e) (a * e + b * c) :=
  composeNorms

example : ∀ (x y z : ℕ), 0 < x → 0 < y →
    (T x y z ↔ ∃ m k, Params m k ∧ z = m ^ 2 + k ^ 2 ∧ Legs x y m k) :=
  primitiveTriples

example : ∀ (d : ℤ) (M N : ℕ), Rep d M → Rep d N → Rep d (M * N) :=
  rep_mul

-- ---------------------------------------------------------------------------------------
-- 2. Concrete mathematical edge cases (Design Acceptance Gate 5)
-- ---------------------------------------------------------------------------------------

example : T 3 4 5 := by
  exact ⟨by norm_num, by decide⟩

example : T 4 3 5 := by
  exact ⟨by norm_num, by decide⟩

example : ¬ T 6 8 10 := by
  intro ⟨_, hcop⟩
  have h : Nat.gcd 6 8 = 2 := by decide
  rw [Nat.Coprime, h] at hcop
  omega

example : Params 2 1 := by
  exact ⟨by omega, by omega, by decide, by omega⟩

example : ¬ Params 3 1 := by
  intro ⟨_, _, _, hpar⟩
  omega

-- Negative integer inputs to squaresAtFour
example : ((-3 : ℤ) ^ 2 % 4 = 0 ∨ (-3 : ℤ) ^ 2 % 4 = 1) ∧ ((-3 : ℤ) ^ 2 + (-5 : ℤ) ^ 2) % 4 ≠ 3 :=
  squaresAtFour (-3) (-5)

-- Signed d in composeNorms and rep_mul
example : Q (-5) 2 1 * Q (-5) 3 1 = Q (-5) (2 * 3 - (-5) * 1 * 1) (2 * 1 + 1 * 3) :=
  composeNorms (-5) 2 1 3 1

example : Rep 1 65 :=
  rep_mul 1 5 13 ⟨2, 1, by unfold Q; norm_num⟩ ⟨2, 3, by unfold Q; norm_num⟩

example : Rep 2 33 :=
  rep_mul 2 3 11 ⟨1, 1, by unfold Q; norm_num⟩ ⟨3, 1, by unfold Q; norm_num⟩

-- Both leg orientations work through primitiveTriples
example : ∃ m k, Params m k ∧ 5 = m ^ 2 + k ^ 2 ∧ Legs 3 4 m k :=
  (primitiveTriples 3 4 5 (by omega) (by omega)).mp ⟨by norm_num, by decide⟩

example : ∃ m k, Params m k ∧ 5 = m ^ 2 + k ^ 2 ∧ Legs 4 3 m k :=
  (primitiveTriples 4 3 5 (by omega) (by omega)).mp ⟨by norm_num, by decide⟩

-- ---------------------------------------------------------------------------------------
-- 3. Non-vacuity checks for spoilers in unrestricted context
-- ---------------------------------------------------------------------------------------

-- W7.7 spoiler: simp [Q]; ring closes composeNorms unrestricted
example (d a b c e : ℤ) : Q d a b * Q d c e = Q d (a * c - d * b * e) (a * e + b * c) := by
  simp [Q]; ring

-- W7.8 spoiler: PythagoreanTriple.coprime_classification closes the forward primitive direction
example (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (h : T x y z) :
    ∃ m k, Params m k ∧ z = m ^ 2 + k ^ 2 ∧ Legs x y m k := by
  have hpt : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    have hmul : x * x + y * y = z * z := by simpa [sq] using h.1
    exact_mod_cast hmul
  have hgcd : Int.gcd (x : ℤ) (y : ℤ) = 1 := by
    simpa [Int.gcd] using h.2
  obtain ⟨m, n, hlegs, hz, hcop, hpar⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hgcd⟩
  have hzm : (z : ℤ) = m ^ 2 + n ^ 2 := by
    rcases hz with hz | hz
    · exact hz
    · nlinarith
  have hm_ne : m ≠ 0 := by
    intro hm0; subst hm0
    rcases hlegs with ⟨_, hy0⟩ | ⟨hx0, _⟩ <;> omega
  have hn_ne : n ≠ 0 := by
    intro hn0; subst hn0
    rcases hlegs with ⟨_, hy0⟩ | ⟨hx0, _⟩ <;> omega
  refine ⟨m.natAbs, n.natAbs, ?_, ?_, ?_⟩
  · refine ⟨Int.natAbs_pos.mpr hn_ne, ?_, ?_, ?_⟩
    · have hmn : n ^ 2 < m ^ 2 := by
        rcases hlegs with ⟨hx', _⟩ | ⟨_, hy'⟩ <;> omega
      have hsq : n.natAbs ^ 2 < m.natAbs ^ 2 := by
        have : (n.natAbs : ℤ) ^ 2 < (m.natAbs : ℤ) ^ 2 := by
          simpa [sq_abs] using hmn
        exact_mod_cast this
      exact lt_of_sq_lt_sq _ _ hsq
    · simpa [Int.gcd] using hcop
    · rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩ <;> omega
  · have hzc : (z : ℤ) = (m.natAbs : ℤ) ^ 2 + (n.natAbs : ℤ) ^ 2 := by
      simpa [sq_abs] using hzm
    exact_mod_cast hzc
  · rcases hlegs with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · left
      have hx2 : (x : ℤ) = (m.natAbs : ℤ) ^ 2 - (n.natAbs : ℤ) ^ 2 := by
        simpa [sq_abs] using hx'
      have hy2 : (y : ℤ) ^ 2 = (2 * (m.natAbs : ℤ) * (n.natAbs : ℤ)) ^ 2 := by
        have : (y : ℤ) ^ 2 = (2 * m * n) ^ 2 := by rw [hy']
        calc (y : ℤ) ^ 2 = 4 * m ^ 2 * n ^ 2 := by linarith
          _ = 4 * (m.natAbs : ℤ) ^ 2 * (n.natAbs : ℤ) ^ 2 := by simp [sq_abs]
          _ = (2 * (m.natAbs : ℤ) * (n.natAbs : ℤ)) ^ 2 := by ring
      have hmn : n.natAbs ^ 2 ≤ m.natAbs ^ 2 := by
        have : (n.natAbs : ℤ) ^ 2 ≤ (m.natAbs : ℤ) ^ 2 := by omega
        exact_mod_cast this
      constructor
      · have hsub : ((m.natAbs ^ 2 - n.natAbs ^ 2 : ℕ) : ℤ) =
            (m.natAbs : ℤ) ^ 2 - (n.natAbs : ℤ) ^ 2 := by
          rw [natCast_sub_eq _ _ hmn]; norm_cast
        exact_mod_cast (hx2.trans hsub.symm)
      · exact eq_of_sq_eq_sq y (2 * m.natAbs * n.natAbs) (by exact_mod_cast hy2)
    · right
      have hy2 : (y : ℤ) = (m.natAbs : ℤ) ^ 2 - (n.natAbs : ℤ) ^ 2 := by
        simpa [sq_abs] using hy'
      have hx2 : (x : ℤ) ^ 2 = (2 * (m.natAbs : ℤ) * (n.natAbs : ℤ)) ^ 2 := by
        have : (x : ℤ) ^ 2 = (2 * m * n) ^ 2 := by rw [hx']
        calc (x : ℤ) ^ 2 = 4 * m ^ 2 * n ^ 2 := by linarith
          _ = 4 * (m.natAbs : ℤ) ^ 2 * (n.natAbs : ℤ) ^ 2 := by simp [sq_abs]
          _ = (2 * (m.natAbs : ℤ) * (n.natAbs : ℤ)) ^ 2 := by ring
      have hmn : n.natAbs ^ 2 ≤ m.natAbs ^ 2 := by
        have : (n.natAbs : ℤ) ^ 2 ≤ (m.natAbs : ℤ) ^ 2 := by omega
        exact_mod_cast this
      constructor
      · have hsub : ((m.natAbs ^ 2 - n.natAbs ^ 2 : ℕ) : ℤ) =
            (m.natAbs : ℤ) ^ 2 - (n.natAbs : ℤ) ^ 2 := by
          rw [natCast_sub_eq _ _ hmn]; norm_cast
        exact_mod_cast (hy2.trans hsub.symm)
      · exact eq_of_sq_eq_sq x (2 * m.natAbs * n.natAbs) (by exact_mod_cast hx2)

-- ---------------------------------------------------------------------------------------
-- 4. Declaration-level transitive axiom audit (Lean.collectAxioms)
-- ---------------------------------------------------------------------------------------

open Lean in
#eval show MetaM Unit from do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    -- Level statements (W7.1–W7.8)
    `NTGame.squaresAtFour,
    `NTGame.oppositeLegs,
    `NTGame.splitHalves,
    `NTGame.splitSquare,
    `NTGame.readParameters,
    `NTGame.makeTriangle,
    `NTGame.composeNorms,
    `NTGame.primitiveTriples,
    -- Rewards
    `NTGame.rep_mul,
    -- HalvesValuations support
    `NTGame.halves,
    `NTGame.factorization_mul_eq_sq,
    `NTGame.factorization_coprime,
    `NTGame.sq_of_even_factorization,
    `NTGame.lt_of_sq_lt_sq,
    `NTGame.sq_le_sq_of_le,
    `NTGame.eq_of_sq_eq_sq,
    `NTGame.pos_of_sq_pos,
    `NTGame.coprime_symm,
    `NTGame.gcd_pos_of_pos_right,
    `NTGame.prime_two_le,
    -- ResidueTools support
    `NTGame.int_emod_four_cases,
    `NTGame.int_sq_emod,
    `NTGame.int_add_emod,
    `NTGame.natCast_sq_emod_four,
    `NTGame.nat_mod_two_cases,
    `NTGame.nat_add_mod,
    `NTGame.nat_sq_mod_two,
    `NTGame.odd_sq_mod_four,
    `NTGame.dvd_two_of_mod_two_eq_zero,
    `NTGame.mod_two_eq_zero_of_dvd_two
  ]
  for decl in targets do
    let axs ← Lean.collectAxioms decl
    let bad := axs.toList.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "Declaration {decl} uses disallowed axioms: {bad}"
  IO.println s!"AXIOM_AUDIT_OK: {targets.length} declarations verified (only propext/Classical.choice/Quot.sound)"

end NTGameTriplesContracts
