import Game.Levels.Clock.L06_minusOneForcesFour

World "Clock"
Level 7
Title "Dialing any subperiod"

Introduction "
We now introduce one major **Library** premise for finite fields — **cyclicity of the unit
group**:

    exists_primitive_root p : ∃ g : (ZMod p)ˣ, orderOf g = p - 1

For every prime `p`, *some* unit `g` generates the entire multiplicative group `(ZMod p)ˣ`
(for example, in `(ZMod 7)ˣ`, `3` has order `6`, though `2` only has order `3` and `1` has
order `1`). This is a deep structural fact supplied as a **Library** card, not a primitive
root algorithm.

Using only `exists_primitive_root` and your `orderDivides` card from Level 4, prove that
for **every** positive divisor `e` of `p - 1`, there is a unit `u : (ZMod p)ˣ` with exact
order `orderOf u = e`.

**Plan.** Write `p - 1 = e * t` (from `hd : e ∣ p - 1`), check `0 < t` (since `2 ≤ p`), and
take `u := g ^ t`. Show mutual divisibility:

1. `(g ^ t) ^ e = g ^ (p - 1) = 1`, so `orderOf (g ^ t) ∣ e` by `orderDivides`.
2. `g ^ (t * orderOf (g ^ t)) = (g ^ t) ^ orderOf (g ^ t) = 1`, so `e * t = orderOf g`
   divides `t * orderOf (g ^ t)`. Cancel the positive left factor `t` with
   `Nat.mul_left_cancel` to get `e ∣ orderOf (g ^ t)`.
3. Conclude `orderOf (g ^ t) = e` by `Nat.dvd_antisymm`.

For example, if `ht : 0 < t` and `hm : t * a = t * b`, then `Nat.mul_left_cancel ht hm`
proves `a = b`.
"

/-- For any positive divisor `e ∣ p - 1`, `(ZMod p)ˣ` contains a unit of exact order `e`. -/
TheoremDoc NTGame.subperiod as "subperiod" in "Proved here"

namespace NTGame

/-- Every positive divisor `e` of `p - 1` occurs as the multiplicative order of a unit in `(ZMod p)ˣ`. -/
Statement subperiod (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) (hd : e ∣ p - 1) :
    ∃ u : (ZMod p)ˣ, orderOf u = e := by
  Hint "Unpack a primitive root `⟨g, hg⟩ := exists_primitive_root {p}` and a cofactor
  `⟨t, ht⟩ := {hd}`. Use `Fact.out` and `Nat.Prime.two_le` to verify `htpos : 0 < t`."
  Hint (hidden := true) "Start with:
  ```lean
  have hp : {p}.Prime := Fact.out
  have hp2 : 2 ≤ {p} := hp.two_le
  obtain ⟨g, hg⟩ := exists_primitive_root {p}
  obtain ⟨t, ht⟩ := {hd}
  have htpos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht
    omega
  ```"
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨g, hg⟩ := exists_primitive_root p
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht
    omega
  Hint "Supply the witness `g ^ t` with `refine ⟨g ^ t, ?_⟩`."
  Hint (hidden := true) "Type `refine ⟨g ^ t, ?_⟩`."
  refine ⟨g ^ t, ?_⟩
  Hint "Show `orderOf (g ^ t) ∣ {e}` by proving `(g ^ t) ^ {e} = 1` and applying `orderDivides`."
  Hint (hidden := true) "Write:
  ```lean
  have hpow : (g ^ t) ^ {e} = 1 := by
    calc (g ^ t) ^ {e} = g ^ (t * {e}) := by rw [← pow_mul]
      _ = g ^ ({e} * t) := by rw [Nat.mul_comm]
      _ = g ^ ({p} - 1) := by rw [← ht]
      _ = g ^ orderOf g := by rw [← hg]
      _ = 1 := pow_orderOf_eq_one_units {p} g
  have hle1 : orderOf (g ^ t) ∣ {e} := orderDivides {p} (g ^ t) {e} hpow
  ```"
  have hpow : (g ^ t) ^ e = 1 := by
    calc (g ^ t) ^ e = g ^ (t * e) := by rw [← pow_mul]
      _ = g ^ (e * t) := by rw [Nat.mul_comm]
      _ = g ^ (p - 1) := by rw [← ht]
      _ = g ^ orderOf g := by rw [← hg]
      _ = 1 := pow_orderOf_eq_one_units p g
  have hle1 : orderOf (g ^ t) ∣ e := orderDivides p (g ^ t) e hpow
  Hint "Now prove the reverse divisibility `{e} ∣ orderOf (g ^ t)`: show
  `g ^ (t * orderOf (g ^ t)) = 1`, apply `orderDivides` to `g`, unpack the witness, and
  cancel `t > 0` with `Nat.mul_left_cancel`."
  Hint (hidden := true) "Write:
  ```lean
  have hpowg : g ^ (t * orderOf (g ^ t)) = 1 := by
    calc g ^ (t * orderOf (g ^ t)) = (g ^ t) ^ orderOf (g ^ t) := pow_mul g t (orderOf (g ^ t))
      _ = 1 := pow_orderOf_eq_one_units {p} (g ^ t)
  have hgdvd : orderOf g ∣ t * orderOf (g ^ t) := orderDivides {p} g (t * orderOf (g ^ t)) hpowg
  rw [hg, ht] at hgdvd
  have hle2 : {e} ∣ orderOf (g ^ t) := by
    obtain ⟨m, hm⟩ := hgdvd
    have hmul : t * orderOf (g ^ t) = t * ({e} * m) := by
      calc t * orderOf (g ^ t) = {e} * t * m := hm
        _ = t * ({e} * m) := by ring
    exact ⟨m, Nat.mul_left_cancel htpos hmul⟩
  ```"
  have hpowg : g ^ (t * orderOf (g ^ t)) = 1 := by
    calc g ^ (t * orderOf (g ^ t)) = (g ^ t) ^ orderOf (g ^ t) := pow_mul g t (orderOf (g ^ t))
      _ = 1 := pow_orderOf_eq_one_units p (g ^ t)
  have hgdvd : orderOf g ∣ t * orderOf (g ^ t) := orderDivides p g (t * orderOf (g ^ t)) hpowg
  rw [hg, ht] at hgdvd
  have hle2 : e ∣ orderOf (g ^ t) := by
    obtain ⟨m, hm⟩ := hgdvd
    have hmul : t * orderOf (g ^ t) = t * (e * m) := by
      calc t * orderOf (g ^ t) = e * t * m := hm
        _ = t * (e * m) := by ring
    exact ⟨m, Nat.mul_left_cancel htpos hmul⟩
  Hint "Combine `hle1` and `hle2` with `Nat.dvd_antisymm`."
  Hint (hidden := true) "Type `exact Nat.dvd_antisymm hle1 hle2`."
  exact Nat.dvd_antisymm hle1 hle2

end NTGame

Conclusion "
You can now dial a unit of **any** exact period dividing `p - 1`:

* `e = 4` (when `p % 4 = 1`) will build a square root of `-1` in the boss level right ahead.
* `e = 3` (when `p % 3 = 1`) will return in World 9 (`cubeRootToMinusThree`) to build a
  square root of `-3` from a cube root of unity!
"

NewTheorem NTGame.exists_primitive_root Nat.dvd_antisymm Nat.mul_left_cancel
