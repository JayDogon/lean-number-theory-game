import Game.Levels.Lattice.L04_rootDividesNorm

World "Lattice"
Level 5
Title "Trap the multiplier"

Introduction "
Put the whole Thue machine together for any prime `p` and any **positive** integer `d > 0`
admitting a modular root `h : Root d p` (meaning `∃ r : ZMod p, r ^ 2 = -(d : ZMod p)`).

You will produce integers `a, b, m` with

    0 < m ∧ m < d + 1 ∧ Q d a b = (p : ℤ) * m

Here is the plan, with every bound made explicit so no tactic has to guess a sign:

1. Register `letI : Fact p.Prime := ⟨hp⟩`, unpack `r` from `h`, apply `shortVector p r` to
   obtain `(a, b)`, apply `rootDividesNorm` to get `(p : ℤ) ∣ Q d a b`, and unpack the
   multiplier `m` with `hm : Q d a b = (p : ℤ) * m`.
2. **Strict lower bound (`0 < Q d a b`):** Because `a ≠ 0 ∨ b ≠ 0` and `0 < d`, use
   `sq_pos_of_ne_zero'`, `sq_nonneg'`, `mul_pos'`, and `mul_le_mul_of_nonneg_left'` to show
   `0 < a ^ 2 + d * b ^ 2`.
3. **Strict upper bound (`Q d a b < (p : ℤ) * (d + 1)`):**
   * Turn `|a| ≤ s` and `|b| ≤ s` into `a ^ 2 ≤ s ^ 2` and `b ^ 2 ≤ s ^ 2` via
     `sq_le_sq_of_abs_le`.
   * Scale `b ^ 2 ≤ s ^ 2` by `d ≥ 0` via `mul_le_mul_of_nonneg_left'`.
   * Lift the **strict** lower bound `s ^ 2 < p` from `primeBetweenSquares p hp` to `ℤ`
     using `natCast_lt_natCast` and `push_cast`, then scale by `0 < d + 1` using
     `mul_lt_mul_of_pos_left'`.
   * Combine all linear inequalities with `linarith`.
4. **Cancel `p > 0`:** Apply `lt_of_mul_lt_mul_left'` twice to get `0 < m` and `m < d + 1`.

Both strict inequalities are essential: `0 < m` rules out the trivial vector `(0, 0)`, and
`m < d + 1` forces `m = 1` when `d = 1`, `m ∈ {1, 2}` when `d = 2`, and `m ∈ {1, 2, 3}`
when `d = 3`.
"

/-- For prime `p`, `0 < d`, and `Root d p`, there exist `a, b, m : ℤ` with `0 < m`, `m < d + 1`,
and `Q d a b = (p : ℤ) * m`. -/
TheoremDoc NTGame.smallMultiple as "smallMultiple" in "Proved here"

namespace NTGame

/-- Thue's box produces a positive norm multiple `Q d a b = p * m` with `0 < m < d + 1`. -/
Statement smallMultiple (p : ℕ) (hp : p.Prime) (d : ℤ) (hd : 0 < d) (h : Root d p) :
    ∃ a b m : ℤ, 0 < m ∧ m < d + 1 ∧ Q d a b = (p : ℤ) * m := by
  Hint "Start by installing `letI : Fact {p}.Prime := ⟨{hp}⟩`, unpacking `{h}` to get `r`,
  calling `shortVector {p} r`, and using `rootDividesNorm` to extract `m` with
  `hm : Q {d} a b = ({p} : ℤ) * m`."
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := h
  obtain ⟨a, b, hne, ha, hb, heq⟩ := shortVector p r
  have hdvd : (p : ℤ) ∣ Q d a b := rootDividesNorm d a b p r hr heq
  obtain ⟨m, hm⟩ := hdvd
  have hp0 : (0 : ℤ) < (p : ℤ) := by
    have hp1 : 1 < p := prime_one_lt p hp
    omega
  Hint "Next prove `have hq_pos : 0 < Q {d} {a} {b}` by splitting `{hne} : {a} ≠ 0 ∨ {b} ≠ 0`
  and combining `sq_pos_of_ne_zero'`, `sq_nonneg'`, `mul_pos'`, and
  `mul_le_mul_of_nonneg_left'`."
  Hint (hidden := true) "
  have hq_pos : 0 < Q {d} {a} {b} := by
    unfold Q
    rcases {hne} with ha0 | hb0
    · have h1 : 0 < {a} ^ 2 := sq_pos_of_ne_zero' {a} ha0
      have h2 : 0 ≤ {d} * {b} ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left' {d} 0 ({b} ^ 2) (sq_nonneg' {b}) (by omega)
        linarith
      linarith
    · have h1 : 0 ≤ {a} ^ 2 := sq_nonneg' {a}
      have h2 : 0 < {d} * {b} ^ 2 := mul_pos' {d} ({b} ^ 2) {hd} (sq_pos_of_ne_zero' {b} hb0)
      linarith"
  have hq_pos : 0 < Q d a b := by
    unfold Q
    rcases hne with ha0 | hb0
    · have h1 : 0 < a ^ 2 := sq_pos_of_ne_zero' a ha0
      have h2 : 0 ≤ d * b ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_left' d 0 (b ^ 2) (sq_nonneg' b) (by omega)
        linarith
      linarith
    · have h1 : 0 ≤ a ^ 2 := sq_nonneg' a
      have h2 : 0 < d * b ^ 2 := mul_pos' d (b ^ 2) hd (sq_pos_of_ne_zero' b hb0)
      linarith
  Hint "Now prove `have hq_lt : Q {d} {a} {b} < ({p} : ℤ) * ({d} + 1)`: square `{ha}` and
  `{hb}` via `sq_le_sq_of_abs_le`, scale `{b} ^ 2 ≤ s ^ 2` by `{d}`, lift `(Nat.sqrt {p}) ^ 2 < {p}`
  from `primeBetweenSquares {p} {hp}` via `natCast_lt_natCast`, scale by `{d} + 1`, and finish
  with `linarith`."
  Hint (hidden := true) "
  have hq_lt : Q {d} {a} {b} < ({p} : ℤ) * ({d} + 1) := by
    unfold Q
    have hsqa : {a} ^ 2 ≤ (Nat.sqrt {p} : ℤ) ^ 2 := sq_le_sq_of_abs_le {a} (Nat.sqrt {p} : ℤ) {ha}
    have hsqb : {b} ^ 2 ≤ (Nat.sqrt {p} : ℤ) ^ 2 := sq_le_sq_of_abs_le {b} (Nat.sqrt {p} : ℤ) {hb}
    have hdb : {d} * {b} ^ 2 ≤ {d} * (Nat.sqrt {p} : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_left' {d} ({b} ^ 2) ((Nat.sqrt {p} : ℤ) ^ 2) hsqb (by omega)
    obtain ⟨hlo, _⟩ := primeBetweenSquares {p} {hp}
    have hlt : (Nat.sqrt {p} : ℤ) ^ 2 < ({p} : ℤ) := by
      have h1 := natCast_lt_natCast hlo
      push_cast at h1
      exact h1
    have hscale : ({d} + 1) * (Nat.sqrt {p} : ℤ) ^ 2 < ({d} + 1) * ({p} : ℤ) :=
      mul_lt_mul_of_pos_left' ({d} + 1) ((Nat.sqrt {p} : ℤ) ^ 2) ({p} : ℤ) (by omega) hlt
    linarith"
  have hq_lt : Q d a b < (p : ℤ) * (d + 1) := by
    unfold Q
    have hsqa : a ^ 2 ≤ (Nat.sqrt p : ℤ) ^ 2 := sq_le_sq_of_abs_le a (Nat.sqrt p : ℤ) ha
    have hsqb : b ^ 2 ≤ (Nat.sqrt p : ℤ) ^ 2 := sq_le_sq_of_abs_le b (Nat.sqrt p : ℤ) hb
    have hdb : d * b ^ 2 ≤ d * (Nat.sqrt p : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_left' d (b ^ 2) ((Nat.sqrt p : ℤ) ^ 2) hsqb (by omega)
    obtain ⟨hlo, _⟩ := primeBetweenSquares p hp
    have hlt : (Nat.sqrt p : ℤ) ^ 2 < (p : ℤ) := by
      have h1 := natCast_lt_natCast hlo
      push_cast at h1
      exact h1
    have hscale : (d + 1) * (Nat.sqrt p : ℤ) ^ 2 < (d + 1) * (p : ℤ) :=
      mul_lt_mul_of_pos_left' (d + 1) ((Nat.sqrt p : ℤ) ^ 2) (p : ℤ) (by omega) hlt
    linarith
  Hint "Cancel `0 < ({p} : ℤ)` from `0 < ({p} : ℤ) * {m}` and
  `({p} : ℤ) * {m} < ({p} : ℤ) * ({d} + 1)` with `lt_of_mul_lt_mul_left'`, then pack
  `⟨{a}, {b}, {m}, hm0, hmd, {hm}⟩`."
  have hm0 : 0 < m := lt_of_mul_lt_mul_left' (p : ℤ) 0 m hp0 (by linarith)
  have hmd : m < d + 1 := lt_of_mul_lt_mul_left' (p : ℤ) m (d + 1) hp0 (by linarith)
  exact ⟨a, b, m, hm0, hmd, hm⟩

end NTGame


Conclusion "
You have proved the master box bound used across both World 8 and World 9:

    smallMultiple (p : ℕ) (hp : p.Prime) (d : ℤ) (hd : 0 < d) (h : Root d p) :
      ∃ a b m : ℤ, 0 < m ∧ m < d + 1 ∧ Q d a b = (p : ℤ) * m

Notice that this one theorem works for **every** positive `d`:
* `d = 1` leaves only `m = 1` (immediately winning Level 6);
* `d = 2` leaves `m ∈ {1, 2}` (World 9's first door);
* `d = 3` leaves `m ∈ {1, 2, 3}` (World 9's second door).
"

NewTheorem NTGame.sq_le_sq_of_abs_le NTGame.sq_nonneg' NTGame.sq_pos_of_ne_zero'
  NTGame.mul_pos' NTGame.mul_le_mul_of_nonneg_left' NTGame.mul_lt_mul_of_pos_left'
  NTGame.lt_of_mul_lt_mul_left' NTGame.natCast_lt_natCast
