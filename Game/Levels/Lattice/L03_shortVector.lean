import Game.Levels.Lattice.L02_boxCollision

World "Lattice"
Level 3
Title "Subtract to get a short vector"

Introduction "
From Level 2 you have two distinct points `U, V : Box (Nat.sqrt p)` with
`key p r U = key p r V`. Now form their **signed** coordinate differences in `ℤ` (casting
each coordinate to `ℤ` *before* subtracting, so subtraction never truncates):

    a := (U.1.val : ℤ) - (V.1.val : ℤ)
    b := (U.2.val : ℤ) - (V.2.val : ℤ)

Verify the four properties of `(a, b)`:

1. **Not both zero (`a ≠ 0 ∨ b ≠ 0`):** Notice we do *not* claim both coordinates are
   nonzero — one of them may be `0`! Split on `by_cases h1 : a = 0`; if `a = 0` and
   `b = 0`, then `fin_eq_of_intCast_sub_eq_zero` and `prod_eq_of_components` prove `U = V`,
   contradicting `U ≠ V`.
2. **Coordinate bounds (`|a| ≤ s` and `|b| ≤ s`):** Both are given directly by
   `fin_diff_abs_le`.
3. **Congruence (`(a : ZMod p) = r * (b : ZMod p)`):** Unfold `key` in `hkey`, rewrite the
   cast differences with `zmod_cast_sub_eq`, and rearrange the resulting ring equation in
   `ZMod p` using `calc` and `ring`.
"

/-- For prime `p` and `r : ZMod p`, there exist integers `a, b`, not both zero, with
`|a|, |b| ≤ Nat.sqrt p` and `(a : ZMod p) = r * (b : ZMod p)`. -/
TheoremDoc NTGame.shortVector as "shortVector" in "Proved here"

namespace NTGame

/-- Subtracting a colliding box pair gives a nonzero short integer vector with `a ≡ r * b (mod p)`. -/
Statement shortVector (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ (Nat.sqrt p : ℤ) ∧ |b| ≤ (Nat.sqrt p : ℤ) ∧
      (a : ZMod p) = r * (b : ZMod p) := by
  Hint "Start by unpacking a collision from Level 2:
  `obtain ⟨U, V, hne, hkey⟩ := boxCollision {p} {r}`."
  obtain ⟨U, V, hne, hkey⟩ := boxCollision p r
  Hint "Supply the signed coordinate differences as witnesses and split into four subgoals:
  `refine ⟨(U.1.val : ℤ) - (V.1.val : ℤ), (U.2.val : ℤ) - (V.2.val : ℤ), ?_, ?_, ?_, ?_⟩`."
  refine ⟨(U.1.val : ℤ) - (V.1.val : ℤ), (U.2.val : ℤ) - (V.2.val : ℤ), ?_, ?_, ?_, ?_⟩
  · Hint "Split on whether the first difference is zero:
    `by_cases h1 : (U.1.val : ℤ) - (V.1.val : ℤ) = 0`. If so, pick `right`, assume the
    second difference is `0`, and contradict `{hne}` using `prod_eq_of_components` and
    `fin_eq_of_intCast_sub_eq_zero`."
    Hint (hidden := true) "
    by_cases h1 : (U.1.val : ℤ) - (V.1.val : ℤ) = 0
    · right
      intro h2
      apply {hne}
      exact prod_eq_of_components (fin_eq_of_intCast_sub_eq_zero h1)
        (fin_eq_of_intCast_sub_eq_zero h2)
    · left
      exact h1"
    by_cases h1 : (U.1.val : ℤ) - (V.1.val : ℤ) = 0
    · right
      intro h2
      apply hne
      exact prod_eq_of_components (fin_eq_of_intCast_sub_eq_zero h1)
        (fin_eq_of_intCast_sub_eq_zero h2)
    · left
      exact h1
  · Hint "Bound the first coordinate difference with `fin_diff_abs_le {U}.1 {V}.1`."
    exact fin_diff_abs_le U.1 V.1
  · Hint "Bound the second coordinate difference with `fin_diff_abs_le {U}.2 {V}.2`."
    exact fin_diff_abs_le U.2 V.2
  · Hint "Unfold `key` at `{hkey}`, rewrite both casts with `zmod_cast_sub_eq`, then rearrange
    `({U}.1.val : ZMod {p}) - {r} * ({U}.2.val : ZMod {p}) = ({V}.1.val : ZMod {p}) - {r} * ({V}.2.val : ZMod {p})`
    in the ring `ZMod {p}` via `calc` and `ring`."
    Hint (hidden := true) "
    unfold key at {hkey}
    rw [zmod_cast_sub_eq, zmod_cast_sub_eq]
    calc ((({U}.1.val : ℕ) : ZMod {p}) - (({V}.1.val : ℕ) : ZMod {p}))
        = ((({U}.1.val : ℕ) : ZMod {p}) - {r} * (({U}.2.val : ℕ) : ZMod {p}))
          - (({V}.1.val : ℕ) : ZMod {p}) + {r} * (({U}.2.val : ℕ) : ZMod {p}) := by ring
      _ = ((({V}.1.val : ℕ) : ZMod {p}) - {r} * (({V}.2.val : ℕ) : ZMod {p}))
          - (({V}.1.val : ℕ) : ZMod {p}) + {r} * (({U}.2.val : ℕ) : ZMod {p}) := by rw [{hkey}]
      _ = {r} * ((({U}.2.val : ℕ) : ZMod {p}) - (({V}.2.val : ℕ) : ZMod {p})) := by ring"
    unfold key at hkey
    rw [zmod_cast_sub_eq, zmod_cast_sub_eq]
    calc (((U.1.val : ℕ) : ZMod p) - ((V.1.val : ℕ) : ZMod p))
        = (((U.1.val : ℕ) : ZMod p) - r * ((U.2.val : ℕ) : ZMod p))
          - ((V.1.val : ℕ) : ZMod p) + r * ((U.2.val : ℕ) : ZMod p) := by ring
      _ = (((V.1.val : ℕ) : ZMod p) - r * ((V.2.val : ℕ) : ZMod p))
          - ((V.1.val : ℕ) : ZMod p) + r * ((U.2.val : ℕ) : ZMod p) := by rw [hkey]
      _ = r * (((U.2.val : ℕ) : ZMod p) - ((V.2.val : ℕ) : ZMod p)) := by ring

end NTGame


Conclusion "
You have Thue's short vector `(a, b) ∈ ℤ²`: not both zero, both bounded in magnitude by
`Nat.sqrt p`, and satisfying `(a : ZMod p) = r * (b : ZMod p)`. Notice that no division and
no nonzero-denominator assumption were ever needed, and the coordinates may be negative or
zero (just not *both* zero).
"

NewTheorem NTGame.fin_diff_abs_le NTGame.fin_eq_of_intCast_sub_eq_zero
  NTGame.prod_eq_of_components NTGame.zmod_cast_sub_eq
