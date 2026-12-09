import Game.Levels.Divisors.L06_boundDivisor

World "Divisors"
Level 7
Title "Boss: integer linear combinations"

Introduction "
If an integer `d` divides both `a` and `b`, then `d` divides every **integer linear
combination** `s * a + t * b`, for any coefficients `s, t : ℤ` — including negative ones.

No new tactics are needed for this boss; every tool is already in your inventory. Unpack
both divisibility hypotheses, construct a single witness for `s * a + t * b` from the two
witnesses you obtain, and verify the resulting algebraic identity in `ℤ`.
"

/-- If `d ∣ a` and `d ∣ b` on `ℤ`, then `d ∣ s * a + t * b` for any `s, t : ℤ`. -/
TheoremDoc NTGame.linearCombo as "linearCombo" in "Proved here"

namespace NTGame

/-- Divisibility on `ℤ` is closed under integer linear combinations. -/
Statement linearCombo (d a b s t : ℤ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ s * a + t * b := by
  Hint "Unpack both `{ha} : {d} ∣ {a}` and `{hb} : {d} ∣ {b}` into witnesses and equations."
  obtain ⟨u, hu⟩ := ha
  Hint "Now unpack `{hb} : {d} ∣ {b}` as well."
  obtain ⟨v, hv⟩ := hb
  Hint "You have `{hu} : {a} = {d} * {u}` and `{hv} : {b} = {d} * {v}`. Substitute them
  mentally into `{s} * {a} + {t} * {b}` and factor out `{d}`: what is the new witness?"
  Hint (hidden := true) "The witness is `{s} * {u} + {t} * {v}`. Type
  `use {s} * {u} + {t} * {v}`, then `rw [{hu}, {hv}]`, then `ring`."
  Branch
    refine ⟨s * u + t * v, ?_⟩
    rw [hu, hv]
    ring
  Branch
    have hc : s * a + t * b = d * (s * u + t * v) := by
      rw [hu, hv]
      ring
    exact ⟨s * u + t * v, hc⟩
  use s * u + t * v
  Hint "Rewrite `{a}` and `{b}` using `{hu}` and `{hv}`, then close the polynomial identity
  with `ring`."
  rw [hu, hv]
  ring

end NTGame


Conclusion "
**World complete.** You have earned your first transferable certificate card:

    linearCombo (d a b s t : ℤ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ s * a + t * b

Because `s` and `t` are arbitrary integers, one theorem covers sums (`s = 1, t = 1`),
differences (`s = 1, t = -1`), and every signed combination in between. You will use
`linearCombo` directly in **Euclid's engine** to turn Bézout's signed identity into coprime
cancellation, and in **Escape every bound** to prove that no prime divides two consecutive
numbers.
"
