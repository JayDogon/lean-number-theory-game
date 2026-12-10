import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Spike W9: the Gauss count for a = -2, and the Legendre route to a root of -2. -/

namespace NTGameSpike

/-- The positive half-system elements sent into the upper half by multiplication by `a`. -/
def Count (p : ℕ) [Fact p.Prime] (a : ℤ) : ℕ :=
  ((Finset.Ico 1 (p / 2 + 1)).filter fun j : ℕ => p / 2 < ((a : ZMod p) * (j : ZMod p)).val).card

#check @ZMod.gauss_lemma
#check @legendreSym.eq_one_iff
#check @ZMod.neg_val
#check @ZMod.val_natCast

/-- The interval card: a pointwise iff turns the count into a length. -/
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
  rw [this, Nat.card_Ico]; omega

theorem val_neg_natCast (p : ℕ) [Fact p.Prime] (t : ℕ) (h1 : 1 ≤ t) (h2 : t < p) :
    (-(t : ZMod p)).val = p - t := by
  rw [ZMod.neg_val, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  have : (t : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  simp [this]

theorem countNegTwo (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Count p (-2) = (p / 2) / 2 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  unfold Count
  apply card_filter_Ico_iff (p / 2) ((p / 2) / 2) (Nat.div_le_self _ _)
  intro j hj1 hj2
  have hval : (((-2 : ℤ) : ZMod p) * (j : ZMod p)).val = p - 2 * j := by
    have : (((-2 : ℤ) : ZMod p) * (j : ZMod p)) = -((2 * j : ℕ) : ZMod p) := by
      push_cast; ring
    rw [this, val_neg_natCast p (2 * j) (by omega) (by omega)]
  rw [hval]
  omega

theorem negTwoRoot_of_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ r : ZMod p, r^2 = -2 := by
  have hp : p.Prime := Fact.out
  have h0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have : (p : ℤ) ∣ 2 := by
      have := Int.dvd_neg.1 h0; simpa using this
    have := Int.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
  have hg := ZMod.gauss_lemma hp2 h0
  have hcount : ((Finset.Ico 1 (p / 2).succ).filter fun x : ℕ => p / 2 < ((-2 : ℤ) * x : ZMod p).val).card
      = (p / 2) / 2 := by
    have := countNegTwo p hp2
    unfold Count at this
    convert this using 3
  rw [hcount] at hg
  have heven : Even ((p / 2) / 2) := by
    rcases h with h | h <;> · rw [Nat.even_iff]; omega
  rw [heven.neg_one_pow] at hg
  have hsq := (legendreSym.eq_one_iff p h0).1 hg
  obtain ⟨r, hr⟩ := hsq
  exact ⟨r, by rw [sq, ← hr]; push_cast; ring⟩

end NTGameSpike
