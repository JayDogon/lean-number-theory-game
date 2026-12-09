import Game.Levels.Cox.L05_cubeRootToMinusThree

World "Cox"
Level 6
Title "Eliminate m = 2 and fold m = 3"

Introduction "
Now open Lock 2 (**descent**) of Door 2. For `d = 3`, `smallMultiple` bounds the multiplier
to `0 < m < 4`, leaving `m = 2` and `m = 3` to dispose of when `p` is **odd** (`p % 2 = 1`):

    Q 3 a b = p * m   with   m = 2 ∨ m = 3

The two cases behave completely differently:

* **`m = 2` is impossible:** Since `p` is odd, `(p * 2) % 4 = 2`. Yet by `squaresAtFour`,
  both `a ^ 2 % 4` and `b ^ 2 % 4` lie in `{0, 1}`, so `(a ^ 2 + 3 * b ^ 2) % 4` can only be
  `0`, `1`, or `3` — never `2`!
* **`m = 3` folds cleanly:** Try `p = 19` and multiplier `3`: `57 = 3 ^ 2 + 3 * 4 ^ 2`. Which
  coordinate is forced to be divisible by `3`, and which stays unchanged? Reducing
  `a ^ 2 + 3 * b ^ 2 = 3 * p` modulo `3` forces `a = 3 * c` (`int_emod_three_cases`), and
  cancelling `3` in `ℤ` yields `19 = 4 ^ 2 + 3 * 1 ^ 2` — pair `(b, c)`, with no illicit
  division by `√3`.
"

/-- **[Descent]** For odd `p : ℤ` and `m = 2 ∨ m = 3`, `Q 3 a b = p * m` implies `∃ x y, Q 3 x y = p`. -/
TheoremDoc NTGame.removeThreeNorm as "removeThreeNorm" in "Proved here"

namespace NTGame

/-- For odd `p`, `m = 2` is impossible modulo `4` and `m = 3` folds via `(b, a / 3)`. -/
Statement removeThreeNorm (p a b m : ℤ) (ho : p % 2 = 1) (hm : m = 2 ∨ m = 3)
    (h : Q 3 a b = p * m) : ∃ x y : ℤ, Q 3 x y = p := by
  Hint "Unfold `Q` in `{h}` and split `{hm} : {m} = 2 ∨ {m} = 3` with `rcases`."
  unfold Q at h
  rcases hm with hm2 | hm3
  · Hint "Case `{m} = 2` is impossible modulo `4`: use `squaresAtFour {a} 0` and
    `squaresAtFour {b} 0` with `int_add_emod` and `int_mul_emod` to show
    `({a} ^ 2 + 3 * {b} ^ 2) % 4` cannot equal `({p} * 2) % 4 = 2`."
    Hint (hidden := true) "
    exfalso
    rw [{hm2}] at {h}
    obtain ⟨ha4, _⟩ := squaresAtFour {a} 0
    obtain ⟨hb4, _⟩ := squaresAtFour {b} 0
    have hsum : ({a} ^ 2 + 3 * {b} ^ 2) % 4 = ({a} ^ 2 % 4 + (3 * {b} ^ 2) % 4) % 4 :=
      int_add_emod ({a} ^ 2) (3 * {b} ^ 2) 4
    have hmul : (3 * {b} ^ 2) % 4 = (3 % 4 * ({b} ^ 2 % 4)) % 4 := int_mul_emod 3 ({b} ^ 2) 4
    rw [{h}] at hsum
    rcases ha4 with ha0 | ha1
    · rcases hb4 with hb0 | hb1
      · rw [ha0, hmul, hb0] at hsum; omega
      · rw [ha0, hmul, hb1] at hsum; omega
    · rcases hb4 with hb0 | hb1
      · rw [ha1, hmul, hb0] at hsum; omega
      · rw [ha1, hmul, hb1] at hsum; omega"
    exfalso
    rw [hm2] at h
    obtain ⟨ha4, _⟩ := squaresAtFour a 0
    obtain ⟨hb4, _⟩ := squaresAtFour b 0
    have hsum : (a ^ 2 + 3 * b ^ 2) % 4 = (a ^ 2 % 4 + (3 * b ^ 2) % 4) % 4 :=
      int_add_emod (a ^ 2) (3 * b ^ 2) 4
    have hmul : (3 * b ^ 2) % 4 = (3 % 4 * (b ^ 2 % 4)) % 4 := int_mul_emod 3 (b ^ 2) 4
    rw [h] at hsum
    rcases ha4 with ha0 | ha1
    · rcases hb4 with hb0 | hb1
      · rw [ha0, hmul, hb0] at hsum
        omega
      · rw [ha0, hmul, hb1] at hsum
        omega
    · rcases hb4 with hb0 | hb1
      · rw [ha1, hmul, hb0] at hsum
        omega
      · rw [ha1, hmul, hb1] at hsum
        omega
  · Hint "Try `p = 19` and multiplier `3`: `57 = 3 ^ 2 + 3 * 4 ^ 2`. Which coordinate is
    forced to be divisible by `3`, and which stays unchanged? Prove `{a} % 3 = 0` via
    `int_sq_emod {a} 3` and `int_emod_three_cases {a}`, set `c := {a} / 3`, and supply
    `({b}, c)`."
    Hint (hidden := true) "
    rw [{hm3}] at {h}
    have ha3sq : {a} ^ 2 % 3 = 0 := by omega
    have ha3 : {a} % 3 = 0 := by
      rw [int_sq_emod {a} 3] at ha3sq
      rcases int_emod_three_cases {a} with h0 | h1 | h2
      · exact h0
      · rw [h1] at ha3sq; norm_num at ha3sq
      · rw [h2] at ha3sq; norm_num at ha3sq
    let c := {a} / 3
    have ha : {a} = 3 * c := by omega
    refine ⟨{b}, c, ?_⟩
    unfold Q
    have h3 : ({b} ^ 2 + 3 * c ^ 2) * 3 = {p} * 3 := by
      rw [← {h}, ha]
      ring
    linarith"
    rw [hm3] at h
    have ha3sq : a ^ 2 % 3 = 0 := by omega
    have ha3 : a % 3 = 0 := by
      rw [int_sq_emod a 3] at ha3sq
      rcases int_emod_three_cases a with h0 | h1 | h2
      · exact h0
      · rw [h1] at ha3sq
        norm_num at ha3sq
      · rw [h2] at ha3sq
        norm_num at ha3sq
    let c := a / 3
    have ha : a = 3 * c := by omega
    refine ⟨b, c, ?_⟩
    unfold Q
    have h3 : (b ^ 2 + 3 * c ^ 2) * 3 = p * 3 := by
      rw [← h, ha]
      ring
    linarith

end NTGame

Conclusion "
That explains why `p % 2 = 1` was essential: for `p = 2`, `m = 2` *is* achievable
(`1 ^ 2 + 3 * 1 ^ 2 = 4 = 2 * 2`), so the mod-`4` obstruction disappears when `p` is even!

Now wire `smallMultiple` and `removeThreeNorm` into the odd-prime bridge `Root 3 p → Rep 3 p`.
"

NewTheorem NTGame.int_emod_three_cases
