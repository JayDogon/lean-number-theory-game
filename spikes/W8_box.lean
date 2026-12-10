import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Spike W8: prime between squares, box collision (pigeonhole), short vector. -/

namespace NTGameSpike

abbrev Box (s : ℕ) := Fin (s+1) × Fin (s+1)

def key (p : ℕ) (r : ZMod p) (U : Box s) : ZMod p :=
  ((U.1.val : ℕ) : ZMod p) - r * ((U.2.val : ℕ) : ZMod p)

theorem primeBetweenSquares (p : ℕ) (hp : p.Prime) :
    (Nat.sqrt p)^2 < p ∧ p < (Nat.sqrt p + 1)^2 := by
  constructor
  · rcases Nat.lt_or_eq_of_le (Nat.sqrt_le' p) with h | h
    · exact h
    · exfalso
      -- `p = s * s` with `p` prime: `s = 1` or `s = p`, neither works
      have hs : Nat.sqrt p ∣ p := Dvd.intro (Nat.sqrt p) (h.symm.trans (pow_two _)).symm
      rcases (Nat.dvd_prime hp).1 hs with h1 | h1
      · rw [h1] at h
        exact hp.one_lt.ne' (by omega)
      · exact (Nat.sqrt_lt_self hp.one_lt).ne h1
  · exact Nat.lt_succ_sqrt' p

theorem boxCollision (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    ∃ U V : Box (Nat.sqrt p), U ≠ V ∧ key p r U = key p r V := by
  have hcard : Fintype.card (ZMod p) < Fintype.card (Box (Nat.sqrt p)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    have := Nat.lt_succ_sqrt' p
    rw [sq] at this
    exact this
  exact Fintype.exists_ne_map_eq_of_card_lt (key p r) hcard

theorem shortVector (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ (Nat.sqrt p : ℤ) ∧ |b| ≤ (Nat.sqrt p : ℤ) ∧
      (a : ZMod p) = r * (b : ZMod p) := by
  obtain ⟨U, V, hne, hkey⟩ := boxCollision p r
  refine ⟨(U.1.val : ℤ) - (V.1.val : ℤ), (U.2.val : ℤ) - (V.2.val : ℤ), ?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne ((U.1.val : ℤ) - (V.1.val : ℤ)) 0 with h1 | h1
    · right
      intro h2
      apply hne
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · left
      exact h1
  · have := U.1.isLt; have := V.1.isLt; rw [abs_le]; constructor <;> omega
  · have := U.2.isLt; have := V.2.isLt; rw [abs_le]; constructor <;> omega
  · unfold key at hkey
    push_cast
    linear_combination hkey

theorem rootDividesNorm (d a b : ℤ) (p : ℕ) (r : ZMod p) (h : r^2 = -(d : ZMod p))
    (e : (a : ZMod p) = r * (b : ZMod p)) : (p : ℤ) ∣ a^2 + d*b^2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [e]
  linear_combination (b : ZMod p)^2 * h

end NTGameSpike
