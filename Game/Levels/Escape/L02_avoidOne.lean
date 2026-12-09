import Game.Levels.Escape.L01_inFactorial

World "Escape"
Level 2
Title "A prime cannot divide two neighbours"

Introduction "
If a prime `p` divides both `t` and `v`, then `v` is neither `t + 1` nor `t - 1`: in both
cases `p` would divide the difference `1`. The statement is two-sided (`v ≠ t + 1` and
`v + 1 ≠ t`) so that it serves both the `n! + 1` and the `q * n! - 1` constructions later,
and it avoids natural subtraction entirely: subtract in `ℤ` with `linearCombo` (coefficients
`1` and `-1`), then come back with `natCast_dvd_natCast_iff`, `natUnit`, and
`Nat.Prime.two_le hp : 2 ≤ p`.

`v ≠ t + 1` means `v = t + 1 → False`, so each half starts with `intro`.
"

/-- A prime dividing `t` and `v` forbids `v = t + 1` and `v + 1 = t`. -/
TheoremDoc NTGame.avoidOne as "avoidOne" in "Proved here"

namespace NTGame

/-- A prime dividing two numbers cannot have them one apart. -/
Statement avoidOne (p t v : ℕ) (hp : p.Prime) (ht : p ∣ t) (hv : p ∣ v) :
    v ≠ t + 1 ∧ v + 1 ≠ t := by
  Hint "Move both divisibilities to `ℤ` and record `2 ≤ {p}`:
  `have htz : ({p} : ℤ) ∣ ({t} : ℤ) := Iff.mpr (natCast_dvd_natCast_iff {p} {t}) {ht}` (same for `{v}`),
  `have h2 := Nat.Prime.two_le {hp}`. Then `constructor`."
  have htz : (p : ℤ) ∣ (t : ℤ) := Iff.mpr (natCast_dvd_natCast_iff p t) ht
  have hvz : (p : ℤ) ∣ (v : ℤ) := Iff.mpr (natCast_dvd_natCast_iff p v) hv
  have h2 := Nat.Prime.two_le hp
  constructor
  · Hint "`intro hvt` gives `hvt : {v} = {t} + 1`. Then `{p}` divides `1 * ↑{v} + (-1) * ↑{t}`
    (`linearCombo`), and that expression equals `1`."
    Hint (hidden := true) "
    have h1 := linearCombo ({p} : ℤ) ({v} : ℤ) ({t} : ℤ) 1 (-1) {hvz} {htz}
    have hone : 1 * ({v} : ℤ) + (-1) * ({t} : ℤ) = 1 := by
      rw [hvt]
      push_cast
      ring
    rw [hone, ← natCast_one_eq] at h1
    have hp1 : {p} = 1 := Iff.mp (natUnit {p}) (Iff.mp (natCast_dvd_natCast_iff {p} 1) h1)
    omega"
    intro hvt
    have h1 := linearCombo (p : ℤ) (v : ℤ) (t : ℤ) 1 (-1) hvz htz
    have hone : 1 * (v : ℤ) + (-1) * (t : ℤ) = 1 := by
      rw [hvt]
      push_cast
      ring
    rw [hone, ← natCast_one_eq] at h1
    have hp1 : p = 1 := Iff.mp (natUnit p) (Iff.mp (natCast_dvd_natCast_iff p 1) h1)
    omega
  · Hint "Symmetric: `intro hvt` gives `hvt : {v} + 1 = {t}`; now `1 * ↑{t} + (-1) * ↑{v} = 1`."
    Hint (hidden := true) "
    have h1 := linearCombo ({p} : ℤ) ({t} : ℤ) ({v} : ℤ) 1 (-1) {htz} {hvz}
    have hone : 1 * ({t} : ℤ) + (-1) * ({v} : ℤ) = 1 := by
      rw [← hvt]
      push_cast
      ring
    rw [hone, ← natCast_one_eq] at h1
    have hp1 : {p} = 1 := Iff.mp (natUnit {p}) (Iff.mp (natCast_dvd_natCast_iff {p} 1) h1)
    omega"
    intro hvt
    have h1 := linearCombo (p : ℤ) (t : ℤ) (v : ℤ) 1 (-1) htz hvz
    have hone : 1 * (t : ℤ) + (-1) * (v : ℤ) = 1 := by
      rw [← hvt]
      push_cast
      ring
    rw [hone, ← natCast_one_eq] at h1
    have hp1 : p = 1 := Iff.mp (natUnit p) (Iff.mp (natCast_dvd_natCast_iff p 1) h1)
    omega

end NTGame

Conclusion "
No natural subtraction was needed: the signed difference lives in `ℤ`, and `linearCombo`
with coefficients `1, -1` is the subtraction. Both orientations are now a single card.
"

NewTheorem NTGame.natCast_one_eq
