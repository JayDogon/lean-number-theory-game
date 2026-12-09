# The Prime Atlas: world map and level design script

This is the author’s guide to the 62 puzzles in the Lean 4 game. **It contains spoilers.** Each entry below gives the actual goal, the first prompt attached to the reference proof, the cards introduced on that level, and links to the full script and its proof tests. A level file contains the introduction, goal-dependent hints, alternate proof branches where supplied, complete Lean solution, and closing explanation. The player does not see the reference solution when starting a level.

## Player progression

The player starts in Typewriter mode. The first screen explains `n : ℕ`, the turnstile in `⊢ n = n`, where to enter `rfl`, and what changes when a proof closes. In the second level the player can submit a wrong name and repair the same line. In the third, `intro h` turns `⊢ P → P` into `h : P ⊢ P`, so the player sees a tactic change the goal before solving it. By the end of the world the player constructs a divisibility witness. A boss asks the player to combine tools already learned; it does not prescribe one tactic sequence. For example, `Eq.symm hk` and `hk.symm` are both valid ways to use an equality backwards.

Worlds unlock along the arrows below. Levels within a world follow numerical order. The progressions excursion is not a prerequisite for the quadratic-form ending.

```mermaid
flowchart TD
  FirstSteps["First steps (6)"]
  Divisors["The divisor workshop (7)"]
  Euclid["Euclid's engine (7)"]
  Escape["Escape every bound (5)"]
  Clock["The modular clock (8)"]
  Progressions["Primes with a return address (6)"]
  Triples["The right triangle workshop (8)"]
  Lattice["One collision, two squares (7)"]
  Cox["Cox's two doors (8)"]
  FirstSteps --> Divisors
  Divisors --> Euclid
  Euclid --> Escape
  Euclid --> Clock
  Escape --> Progressions
  Clock --> Progressions
  Euclid --> Triples
  Clock --> Lattice
  Triples --> Lattice
  Lattice --> Cox
```

| World | Requires | Purpose |
|---|---|---|
| [First steps](#firststeps) | None | Read the goal, distinguish a hypothesis from a tactic, and build a divisibility witness. No Lean commands are assumed. |
| [The divisor workshop](#divisors) | First steps | Unpack witnesses, choose the right number system, and recombine witnesses with signed coefficients. |
| [Euclid's engine](#euclid) | The divisor workshop | Run the Euclidean algorithm backwards to obtain Bézout coefficients; use them to cancel a coprime factor. |
| [Escape every bound](#escape) | Euclid's engine | A prime divisor of n! + 1 escapes the proposed bound. Turn that statement into infinitude of a set. |
| [The modular clock](#clock) | Euclid's engine | Permute the units modulo a prime. Use the size of the group and the order of an element to decide when −1 is a square. |
| [Primes with a return address](#progressions) | Escape every bound, The modular clock | For residues −1 modulo 4 or 6, choose the right prime factor. For residue 1 modulo 4, every prime factor of the constructed odd number works. |
| [The right triangle workshop](#triples) | Euclid's engine | Recover the parameters of a positive primitive right triangle from two coprime factors of a square; then run the construction in reverse. |
| [One collision, two squares](#lattice) | The modular clock, The right triangle workshop | Two points in a finite box have the same residue. Subtract them over the integers to obtain a short vector; its norm gives a representation. |
| [Cox's two doors](#cox) | One collision, two squares | Separate finding a modular root from removing a multiplier of the prime. Do both for x² + 2y² and x² + 3y². |

## Reading or changing a script

- `Statement` is the exact theorem the player must prove. For a named level, finishing it earns a theorem for use in later levels. `Hint` matches the current goal and hypotheses; `Hint (hidden := true)` supplies help on request. `Branch` lets an author attach a hint to a legitimate different route. The first prompt below preserves the engine’s `{variable}` substitution syntax.
- `NewTactic`, `NewTheorem` and `NewDefinition` add cards. An empty list of new cards does **not** mean an empty inventory: prior levels still supply their tools. Strict mode distinguishes using a legitimate earlier result from importing a ready-made answer. Each linked JSON fixture contains player-input steps used in testing, not merely the theorem declaration.
- Keep world IDs, level numbers and theorem names stable: a returning player’s progress refers to those identities. Change the goal, hints and fixtures together. [Game.lean](../Game.lean) assembles the worlds, [the level manifest](../policy/levels.json) records stable identities and edges, and [the verification script](../verify.sh) checks a release. Regenerate this guide after an edit with `python3 scripts/render-level-design.py > docs/LEVEL-DESIGN.md` from the repo root.


<a id="firststeps"></a>

## 1. First steps

Read the goal, distinguish a hypothesis from a tactic, and build a divisibility witness. No Lean commands are assumed.

### 1.1 · The same on both sides

```lean
firstReflection (n : ℕ) : n = n
```

**First prompt:** Type `rfl` into the box at the bottom and press Enter.

**New cards:** tactics: `rfl`

[Full level script](../Game/Levels/FirstSteps/L01_firstReflection.lean) · [Player proof examples and checks](../tests/fixtures/FirstSteps/01.json)

### 1.2 · A hypothesis is a value

```lean
readContext (a b : ℕ) (h : a = b) : a = b
```

**First prompt:** The context contains `{h} : a = b` and the goal is `a = b`. Type `exact {h}`.

**New cards:** tactics: `exact`

[Full level script](../Game/Levels/FirstSteps/L02_readContext.lean) · [Player proof examples and checks](../tests/fixtures/FirstSteps/02.json)

### 1.3 · Open an arrow

```lean
openArrow (P : Prop) : P → P
```

**First prompt:** The goal is an implication. `intro h` assumes its left side under the name `h`.

**New cards:** tactics: `intro`

[Full level script](../Game/Levels/FirstSteps/L03_openArrow.lean) · [Player proof examples and checks](../tests/fixtures/FirstSteps/03.json)

### 1.4 · Work backwards

```lean
workBackward (P R : Prop) (f : P → R) (h : P) : R
```

**First prompt:** Which hypothesis has the goal as its right-hand side? `apply` it: the goal becomes its left-hand side. (Or use it forwards: `exact {f} {h}`.)

**New cards:** tactics: `apply`

[Full level script](../Game/Levels/FirstSteps/L04_workBackward.lean) · [Player proof examples and checks](../tests/fixtures/FirstSteps/04.json)

### 1.5 · Rewrite with an equation

```lean
changeLabel (a b c : ℕ) (h : a = b) (k : b = c) : a = c
```

**First prompt:** Replace `{a}` in the goal using `{h}`: type `rw [{h}]`. (Rewriting with `{k}` from right to left, `rw [← {k}]`, also works.)

**New cards:** tactics: `rw`; theorems: `Eq.symm`, `Eq.trans`

[Full level script](../Game/Levels/FirstSteps/L05_changeLabel.lean) · [Player proof examples and checks](../tests/fixtures/FirstSteps/05.json)

### 1.6 · Boss: build a witness

```lean
packDivisor (a b k : ℕ) (h : b = a * k) : a ∣ b
```

**First prompt:** The goal unfolds to `∃ t, {b} = {a} * t`. The witness is the number `t` that makes `{b} = {a} * t` true; the context already contains an equation of that shape.

**New cards:** tactics: `use`, `refine`; definitions: `Dvd`

[Full level script](../Game/Levels/FirstSteps/L06_packDivisor.lean) · [Player proof examples and checks](../tests/fixtures/FirstSteps/06.json)

<a id="divisors"></a>

## 2. The divisor workshop

Unpack witnesses, choose the right number system, and recombine witnesses with signed coefficients.

### 2.1 · Take a divisibility apart

```lean
unpackDivisor (a b : ℕ) (h : a ∣ b) : ∃ t, b = t * a
```

**First prompt:** Take the hypothesis apart first: `obtain ⟨t, ht⟩ := {h}`.

**New cards:** tactics: `obtain`, `rcases`; theorems: `Nat.mul_comm`

[Full level script](../Game/Levels/Divisors/L01_unpackDivisor.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/01.json)

### 2.2 · Chain two divisibilities

```lean
chainDivisor (a b c : ℕ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c
```

**First prompt:** Unpack both hypotheses: `obtain ⟨t, ht⟩ := {hab}` and `obtain ⟨u, hu⟩ := {hbc}`.

**New cards:** tactics: `calc`, `have`; theorems: `Nat.mul_assoc`

[Full level script](../Game/Levels/Divisors/L02_chainDivisor.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/02.json)

### 2.3 · Two subtractions

```lean
twoSubtractions (a b : ℕ) :
    (a ≤ b → a - b = 0) ∧ (((a : ℤ) - (b : ℤ)) + b = a)
```

**First prompt:** Split the conjunction into its two subgoals with `constructor`.

**New cards:** tactics: `constructor`, `omega`, `ring`; theorems: `NTGame.natCast_sub_eq`

[Full level script](../Game/Levels/Divisors/L03_twoSubtractions.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/03.json)

### 2.4 · The only natural unit

```lean
natUnit (u : ℕ) : u ∣ 1 ↔ u = 1
```

**First prompt:** Split the equivalence `↔` into its two implications with `constructor`.

**New cards:** theorems: `Nat.eq_one_of_mul_eq_one_right`, `Iff.mp`, `Iff.mpr`

[Full level script](../Game/Levels/Divisors/L04_natUnit.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/04.json)

### 2.5 · Units of the integers

```lean
intUnits (u : ℤ) : u ∣ 1 ↔ u = 1 ∨ u = -1
```

**First prompt:** Split the equivalence `↔` with `constructor`.

**New cards:** tactics: `left`, `right`; definitions: `Int.natAbs`; theorems: `Int.natAbs_mul`, `Int.natAbs_eq`

[Full level script](../Game/Levels/Divisors/L05_intUnits.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/05.json)

### 2.6 · A positive multiple bounds its divisor

```lean
boundDivisor (a b : ℕ) (hb : 0 < b) (h : a ∣ b) : a ≤ b
```

**First prompt:** Unpack `{h} : {a} ∣ {b}` into a witness `t` and equation `ht : {b} = {a} * t`.

**New cards:** tactics: `by_cases`, `linarith`; theorems: `Nat.mul_le_mul_left`, `le_trans`

[Full level script](../Game/Levels/Divisors/L06_boundDivisor.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/06.json)

### 2.7 · Boss: integer linear combinations

```lean
linearCombo (d a b s t : ℤ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ s * a + t * b
```

**First prompt:** Unpack both `{ha} : {d} ∣ {a}` and `{hb} : {d} ∣ {b}` into witnesses and equations.

**New cards:** No new cards.

[Full level script](../Game/Levels/Divisors/L07_linearCombo.lean) · [Player proof examples and checks](../tests/fixtures/Divisors/07.json)

<a id="euclid"></a>

## 3. Euclid's engine

Run the Euclidean algorithm backwards to obtain Bézout coefficients; use them to cancel a coprime factor.

### 3.1 · The universal property of the gcd

```lean
gcdTest (d a b : ℕ) : d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b
```

**First prompt:** Split the equivalence with `constructor`.

**New cards:** theorems: `Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, `Nat.dvd_gcd`; definitions: `Nat.gcd`, `Nat.Coprime`

[Full level script](../Game/Levels/Euclid/L01_gcdTest.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/01.json)

### 3.2 · One step of the coefficient update

```lean
liftBezoutStep (q r a b g u v : ℤ) (h : b = q * a + r) (e : g = u * r + v * a) :
    g = (v - u * q) * a + u * b
```

**First prompt:** Substitute: `rw [{e}, {h}]`, then the goal is a polynomial identity.

**New cards:** No new cards.

[Full level script](../Game/Levels/Euclid/L02_liftBezoutStep.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/02.json)

### 3.3 · Bézout's identity

```lean
bezout (a b : ℕ) : ∃ s t : ℤ, (Nat.gcd a b : ℤ) = s * (a : ℤ) + t * (b : ℤ)
```

**First prompt:** Start the strong induction: `induction {a} using Nat.strong_induction_on generalizing {b} with` and on the next line (Shift+Enter) `| ind {a} ih => by_cases ha : {a} = 0` — or put the `by_cases` on its own line, indented under the case.

**New cards:** tactics: `induction`, `push_cast`, `let`; theorems: `Nat.gcd_rec`, `Nat.gcd_zero_left`, `Nat.mod_lt`, `Nat.mod_add_div`, `NTGame.divModCast`, `Nat.strong_induction_on`

[Full level script](../Game/Levels/Euclid/L03_bezout.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/03.json)

### 3.4 · Coprime cancellation

```lean
cancelCoprime (a b c : ℕ) (h : a.Coprime b) (hd : a ∣ b * c) : a ∣ c
```

**First prompt:** Get Bézout coefficients for `{a}` and `{b}`: `obtain ⟨s, t, hst⟩ := bezout {a} {b}`.

**New cards:** theorems: `NTGame.natCast_dvd_natCast_iff`, `NTGame.natCast_mul_eq`, `NTGame.natCast_add_eq`, `NTGame.natCast_inj_iff`

[Full level script](../Game/Levels/Euclid/L04_cancelCoprime.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/04.json)

### 3.5 · A prime is coprime or divides

```lean
primeOrCoprime (p a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) : p.Coprime a
```

**First prompt:** What can `Nat.gcd {p} {a}`, a divisor of the prime `{p}`, be? Ask the card: `have hg := Nat.Prime.eq_one_or_self_of_dvd {hp} (Nat.gcd {p} {a}) (Nat.gcd_dvd_left {p} {a})`.

**New cards:** tactics: `exfalso`, `by_contra`; theorems: `Nat.Prime.eq_one_or_self_of_dvd`, `Nat.Prime.two_le`; definitions: `Nat.Prime`

[Full level script](../Game/Levels/Euclid/L05_primeOrCoprime.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/05.json)

### 3.6 · Every number above 1 has a prime factor

```lean
primeFactor (n : ℕ) (hn : 1 < n) : ∃ p : ℕ, p.Prime ∧ p ∣ n
```

**First prompt:** First record that a candidate exists: `have hex : ∃ d, 2 ≤ d ∧ d ∣ n := ⟨n, hn, 1, by ring⟩` (`1 < n` is the same as `2 ≤ n`, and `n = n * 1`).

**New cards:** theorems: `Nat.find_spec`, `Nat.find_min'`, `Nat.prime_def_lt'`; definitions: `Nat.find`

[Full level script](../Game/Levels/Euclid/L06_primeFactor.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/06.json)

### 3.7 · Boss: Euclid's lemma

```lean
euclidProduct (p a b : ℕ) (hp : p.Prime) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b
```

**First prompt:** Split on `{p} ∣ {a}`: `by_cases hpa : {p} ∣ {a}`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Euclid/L07_euclidProduct.lean) · [Player proof examples and checks](../tests/fixtures/Euclid/07.json)

<a id="escape"></a>

## 4. Escape every bound

A prime divisor of n! + 1 escapes the proposed bound. Turn that statement into infinitude of a set.

### 4.1 · Everything up to n divides n!

```lean
inFactorial (d n : ℕ) (hd : 0 < d) (h : d ≤ n) : d ∣ Nat.factorial n
```

**First prompt:** Start `induction n with` and, on the next lines (Shift+Enter), `| zero => …` and `| succ n ih => …`. You can also give the two cases as bullets after `induction n with` is written in one go; see the template on the `induction` card.

**New cards:** theorems: `Nat.factorial_succ`; definitions: `Nat.factorial`

[Full level script](../Game/Levels/Escape/L01_inFactorial.lean) · [Player proof examples and checks](../tests/fixtures/Escape/01.json)

### 4.2 · A prime cannot divide two neighbours

```lean
avoidOne (p t v : ℕ) (hp : p.Prime) (ht : p ∣ t) (hv : p ∣ v) :
    v ≠ t + 1 ∧ v + 1 ≠ t
```

**First prompt:** Move both divisibilities to `ℤ` and record `2 ≤ {p}`: `have htz : ({p} : ℤ) ∣ ({t} : ℤ) := Iff.mpr (natCast_dvd_natCast_iff {p} {t}) {ht}` (same for `{v}`), `have h2 := Nat.Prime.two_le {hp}`. Then `constructor`.

**New cards:** theorems: `NTGame.natCast_one_eq`

[Full level script](../Game/Levels/Escape/L02_avoidOne.lean) · [Player proof examples and checks](../tests/fixtures/Escape/02.json)

### 4.3 · A prime factor of n! + 1 is larger than n

```lean
factorialEscape (n p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.factorial n + 1) : n < p
```

**First prompt:** `by_cases hlt : n < p`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Escape/L03_factorialEscape.lean) · [Player proof examples and checks](../tests/fixtures/Escape/03.json)

### 4.4 · A prime beyond any bound

```lean
largerPrime (n : ℕ) : ∃ p : ℕ, n < p ∧ p.Prime
```

**First prompt:** Record positivity of the factorial: `have hpos := Nat.factorial_pos n`.

**New cards:** theorems: `Nat.factorial_pos`

[Full level script](../Game/Levels/Escape/L04_largerPrime.lean) · [Player proof examples and checks](../tests/fixtures/Escape/04.json)

### 4.5 · Boss: infinitely many primes

```lean
infinitelyMany : Set.Infinite {p : ℕ | p.Prime}
```

**First prompt:** Assume finiteness: `intro hfin`.

**New cards:** theorems: `NTGame.finite_bounded`; definitions: `Set.Infinite`

[Full level script](../Game/Levels/Escape/L05_infinitelyMany.lean) · [Player proof examples and checks](../tests/fixtures/Escape/05.json)

<a id="clock"></a>

## 5. The modular clock

Permute the units modulo a prime. Use the size of the group and the order of an element to decide when −1 is a square.

### 5.1 · Two times on the same clock

```lean
sameClock (a b : ℤ) (m : ℕ) :
    (a : ZMod m) = (b : ZMod m) ↔ (m : ℤ) ∣ b - a
```

**First prompt:** Rewrite the left-hand side `(a : ZMod m) = (b : ZMod m)` into an integer congruence using `zmod_intCast_eq_iff_modEq`.

**New cards:** tactics: `change`, `simpa`; definitions: `ZMod`; theorems: `NTGame.zmod_intCast_eq_iff_modEq`, `NTGame.int_modEq_iff_dvd`, `NTGame.zmod_intCast_eq_zero_iff_dvd`, `NTGame.zmod_natCast_eq_zero_iff_dvd`

[Full level script](../Game/Levels/Clock/L01_sameClock.lean) · [Player proof examples and checks](../tests/fixtures/Clock/01.json)

### 5.2 · Shuffling the nonzero hours

```lean
moveUnits (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    (∏ v : (ZMod p)ˣ, u * v) = ∏ v : (ZMod p)ˣ, v
```

**First prompt:** First define the permutation `e : (ZMod p)ˣ ≃ (ZMod p)ˣ` sending `v ↦ {u} * v` with inverse `v ↦ {u}⁻¹ * v`, using `let e : (ZMod {p})ˣ ≃ (ZMod {p})ˣ := Equiv.mk …`.

**New cards:** tactics: `letI`, `ext`; definitions: `Fact`, `Units`, `Equiv`, `Equiv.mk`; theorems: `NTGame.prod_reindex_equiv`, `NTGame.units_inv_mul_cancel_left`, `NTGame.units_mul_inv_cancel_left`

[Full level script](../Game/Levels/Clock/L02_moveUnits.lean) · [Player proof examples and checks](../tests/fixtures/Clock/02.json)

### 5.3 · Fermat's little theorem

```lean
fermat (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    a ^ (p - 1) = 1
```

**First prompt:** Start by lifting `{a}` to a unit: `let u : (ZMod {p})ˣ := Units.mk0 {a} {ha}`.

**New cards:** definitions: `Units.mk0`; theorems: `NTGame.prod_mul_distrib_univ`, `NTGame.prod_const_univ`, `NTGame.zmod_card_units`, `NTGame.units_mul_right_cancel`, `one_mul`, `congrArg`, `NTGame.units_val_mk0`, `NTGame.units_val_pow`, `NTGame.units_val_one`

[Full level script](../Game/Levels/Clock/L03_fermat.lean) · [Player proof examples and checks](../tests/fixtures/Clock/03.json)

### 5.4 · The period divides every return

```lean
orderDivides (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) (k : ℕ) (h : u ^ k = 1) :
    orderOf u ∣ k
```

**First prompt:** Set `let d := orderOf {u}`, `let q := {k} / d`, `let r := {k} % d`, and record `hd : 0 < d`, `hud : {u} ^ d = 1`, `hdiv : r + d * q = {k}`, and `hrlt : r < d`.

**New cards:** definitions: `orderOf`; theorems: `NTGame.orderOf_pos_units`, `NTGame.pow_orderOf_eq_one_units`, `NTGame.orderOf_le_of_pow_eq_one_units`, `pow_add`, `pow_mul`, `one_pow`, `mul_one`

[Full level script](../Game/Levels/Clock/L04_orderDivides.lean) · [Player proof examples and checks](../tests/fixtures/Clock/04.json)

### 5.5 · Only two square roots of one

```lean
onlySigns (p : ℕ) [Fact p.Prime] (z : ZMod p) (h : z ^ 2 = 1) :
    z = 1 ∨ z = -1
```

**First prompt:** First show `have hfac : ({z} - 1) * ({z} + 1) = 0` using `calc`, `ring`, and `rw [{h}]`.

**New cards:** theorems: `mul_eq_zero`, `sub_eq_zero`, `eq_neg_of_add_eq_zero_left`

[Full level script](../Game/Levels/Clock/L05_onlySigns.lean) · [Player proof examples and checks](../tests/fixtures/Clock/05.json)

### 5.6 · A root of minus one forces 1 mod 4

```lean
minusOneForcesFour (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : Root 1 p) :
    p % 4 = 1
```

**First prompt:** Extract `hp : {p}.Prime := Fact.out` and `hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} hp {hp2}`, then start a proof by contradiction with `by_contra hne`.

**New cards:** definitions: `NTGame.Root`; theorems: `Fact.out`, `NTGame.prime_odd_of_ne_two`, `NTGame.neg_one_pow_odd`, `NTGame.two_ne_zero_zmod`, `one_ne_zero`

[Full level script](../Game/Levels/Clock/L06_minusOneForcesFour.lean) · [Player proof examples and checks](../tests/fixtures/Clock/06.json)

### 5.7 · Dialing any subperiod

```lean
subperiod (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) (hd : e ∣ p - 1) :
    ∃ u : (ZMod p)ˣ, orderOf u = e
```

**First prompt:** Unpack a primitive root `⟨g, hg⟩ := exists_primitive_root {p}` and a cofactor `⟨t, ht⟩ := {hd}`. Use `Fact.out` and `Nat.Prime.two_le` to verify `htpos : 0 < t`.

**New cards:** theorems: `NTGame.exists_primitive_root`, `Nat.dvd_antisymm`, `Nat.mul_left_cancel`

[Full level script](../Game/Levels/Clock/L07_subperiod.lean) · [Player proof examples and checks](../tests/fixtures/Clock/07.json)

### 5.8 · Boss: when does minus one have a square root?

```lean
minusOneClock (p : ℕ) (hp : p.Prime) :
    Root 1 p ↔ p = 2 ∨ p % 4 = 1
```

**First prompt:** Split the `↔` with `constructor`.

**New cards:** theorems: `NTGame.units_ext`

[Full level script](../Game/Levels/Clock/L08_minusOneClock.lean) · [Player proof examples and checks](../tests/fixtures/Clock/08.json)

<a id="progressions"></a>

## 6. Primes with a return address

For residues −1 modulo 4 or 6, choose the right prime factor. For residue 1 modulo 4, every prime factor of the constructed odd number works.

### 6.1 · A minus-one product needs a minus-one factor

```lean
minusProduct (q a b : ℕ) (hq : q = 4 ∨ q = 6) (h : (a * b) % q = q - 1) :
    a % q = q - 1 ∨ b % q = q - 1
```

**First prompt:** Start by reducing the product modulo `{q}` using `Nat.mul_mod`, and split `{hq}` into the two moduli `q = 4` and `q = 6`.

**New cards:** theorems: `Nat.mul_mod`, `NTGame.mod_four_cases`, `NTGame.mod_six_cases`

[Full level script](../Game/Levels/Progressions/L01_minusProduct.lean) · [Player proof examples and checks](../tests/fixtures/Progressions/01.json)

### 6.2 · Extracting a minus-one prime factor

```lean
minusFactor (q N : ℕ) (hq : q = 4 ∨ q = 6) (h : N % q = q - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % q = q - 1
```

**First prompt:** Set up strong induction on `{N}` using `Nat.strong_induction_on`.

**New cards:** theorems: `Nat.mul_le_mul_right`

[Full level script](../Game/Levels/Progressions/L02_minusFactor.lean) · [Player proof examples and checks](../tests/fixtures/Progressions/02.json)

### 6.3 · Escaping below a minus-one factorial

```lean
newMinusFactor (q n p : ℕ) (hq : q = 4 ∨ q = 6) (hp : p.Prime)
    (hd : p ∣ q * Nat.factorial n - 1) : n < p
```

**First prompt:** First guard the natural subtraction: use `Nat.factorial_pos {n}`, `{hq}`, and `Nat.mul_le_mul` to show `4 ≤ {q} * Nat.factorial {n}`, and record the successor equation `({q} * Nat.factorial {n} - 1) + 1 = {q} * Nat.factorial {n}`.

**New cards:** theorems: `Nat.mul_le_mul`

[Full level script](../Game/Levels/Progressions/L03_newMinusFactor.lean) · [Player proof examples and checks](../tests/fixtures/Progressions/03.json)

### 6.4 · Unboundedly many primes 3 mod 4

```lean
threeFour : UnboundedClass 4 3
```

**First prompt:** Unfold the universal quantifier with `intro n`, verify `(4 * Nat.factorial n - 1) % 4 = 4 - 1` using `Nat.factorial_pos n`, then combine `minusFactor` and `newMinusFactor`.

**New cards:** definitions: `NTGame.UnboundedClass`

[Full level script](../Game/Levels/Progressions/L04_threeFour.lean) · [Player proof examples and checks](../tests/fixtures/Progressions/04.json)

### 6.5 · Unboundedly many primes 5 mod 6

```lean
fiveSix : UnboundedClass 6 5
```

**First prompt:** Follow the Level 4 pattern with `q = 6` and `6 * Nat.factorial n - 1`, supplying `by right; rfl` for the `q = 4 ∨ q = 6` hypothesis.

**New cards:** No new cards.

[Full level script](../Game/Levels/Progressions/L05_fiveSix.lean) · [Player proof examples and checks](../tests/fixtures/Progressions/05.json)

### 6.6 · Boss: unboundedly many primes 1 mod 4

```lean
oneFour : UnboundedClass 4 1
```

**First prompt:** Introduce `n`, define `t := 2 * Nat.factorial n`, and verify `1 < t ^ 2 + 1` (remember `0 < Nat.factorial n` even at `n = 0`), then pick any prime factor `p` of `t ^ 2 + 1` with `primeFactor`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Progressions/L06_oneFour.lean) · [Player proof examples and checks](../tests/fixtures/Progressions/06.json)

<a id="triples"></a>

## 7. The right triangle workshop

Recover the parameters of a positive primitive right triangle from two coprime factors of a square; then run the construction in reverse.

### 7.1 · Squares modulo four

```lean
squaresAtFour (x y : ℤ) :
    (x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1) ∧ (x ^ 2 + y ^ 2) % 4 ≠ 3
```

**First prompt:** Start by proving the one-square table as a reusable `have` for any integer `t : ℤ`, or prove `hx : {x} ^ 2 % 4 = 0 ∨ {x} ^ 2 % 4 = 1` first.

**New cards:** tactics: `norm_num`; theorems: `NTGame.int_emod_four_cases`, `NTGame.int_sq_emod`, `NTGame.int_add_emod`, `NTGame.natCast_sq_emod_four`

[Full level script](../Game/Levels/Triples/L01_squaresAtFour.lean) · [Player proof examples and checks](../tests/fixtures/Triples/01.json)

### 7.2 · Legs of opposite parity

```lean
oppositeLegs (x y z : ℕ) (h : T x y z) : x % 2 ≠ y % 2 ∧ z % 2 = 1
```

**First prompt:** Unpack `{h} : T {x} {y} {z}` into the equation and coprimality: `obtain ⟨hsq, hcop⟩ := {h}`.

**New cards:** definitions: `NTGame.T`; theorems: `NTGame.nat_mod_two_cases`, `NTGame.nat_add_mod`, `NTGame.nat_sq_mod_two`, `NTGame.odd_sq_mod_four`, `NTGame.dvd_two_of_mod_two_eq_zero`

[Full level script](../Game/Levels/Triples/L02_oppositeLegs.lean) · [Player proof examples and checks](../tests/fixtures/Triples/02.json)

### 7.3 · Split into exact halves

```lean
splitHalves (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (h : T x y z) (ho : x % 2 = 1) :
    ∃ A B c : ℕ, 0 < B ∧ B < A ∧ z = A + B ∧ x = A - B ∧ y = 2 * c ∧
      A * B = c ^ 2 ∧ A.Coprime B
```

**First prompt:** Start by calling `oppositeLegs {x} {y} {z} {h}` to learn `{y}` is even and `{z}` is odd, then deduce `{x} < {z}` from `{hy} : 0 < {y}` and `lt_of_sq_lt_sq`.

**New cards:** tactics: `nlinarith`; theorems: `NTGame.halves`, `NTGame.lt_of_sq_lt_sq`, `NTGame.gcd_pos_of_pos_right`, `NTGame.prime_two_le`

[Full level script](../Game/Levels/Triples/L03_splitHalves.lean) · [Player proof examples and checks](../tests/fixtures/Triples/03.json)

### 7.4 · Coprime factors of a square

```lean
splitSquare (A B c : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A.Coprime B)
    (e : A * B = c ^ 2) : ∃ m k : ℕ, A = m ^ 2 ∧ B = k ^ 2
```

**First prompt:** First prove `hAeven : ∀ ℓ, {A}.factorization ℓ % 2 = 0`. Start with `intro ℓ`, call `factorization_mul_eq_sq {A} {B} {c} {hA} {hB} {e} ℓ`, and split `factorization_coprime {A} {B} {h} ℓ`.

**New cards:** definitions: `Nat.factorization`; theorems: `NTGame.factorization_mul_eq_sq`, `NTGame.factorization_coprime`, `NTGame.sq_of_even_factorization`

[Full level script](../Game/Levels/Triples/L04_splitSquare.lean) · [Player proof examples and checks](../tests/fixtures/Triples/04.json)

### 7.5 · Read off Euclid's parameters

```lean
readParameters (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (h : T x y z) (ho : x % 2 = 1) :
    ∃ m k, Params m k ∧ z = m ^ 2 + k ^ 2 ∧ x = m ^ 2 - k ^ 2 ∧ y = 2 * m * k
```

**First prompt:** Keep `z % 2 = 1` from `oppositeLegs {x} {y} {z} {h}`, unpack `splitHalves`, and apply `splitSquare` to `A` and `B`.

**New cards:** definitions: `NTGame.Params`; theorems: `NTGame.eq_of_sq_eq_sq`, `NTGame.pos_of_sq_pos`

[Full level script](../Game/Levels/Triples/L05_readParameters.lean) · [Player proof examples and checks](../tests/fixtures/Triples/05.json)

### 7.6 · Build a primitive triangle

```lean
makeTriangle (m k : ℕ) (h : Params m k) :
    T (m ^ 2 - k ^ 2) (2 * m * k) (m ^ 2 + k ^ 2)
```

**First prompt:** Unpack `{h} : Params {m} {k}` into `hk, hkm, hcop, hpar`, and establish the subtraction guard `hkle : {k} ^ 2 ≤ {m} ^ 2` using `sq_le_sq_of_le`.

**New cards:** theorems: `NTGame.sq_le_sq_of_le`, `NTGame.mod_two_eq_zero_of_dvd_two`

[Full level script](../Game/Levels/Triples/L06_makeTriangle.lean) · [Player proof examples and checks](../tests/fixtures/Triples/06.json)

### 7.7 · Composition of norms

```lean
composeNorms (d a b c e : ℤ) :
    Q d a b * Q d c e = Q d (a * c - d * b * e) (a * e + b * c)
```

**First prompt:** Open the definition of `Q` with `unfold Q` (or `rw [Q, Q, Q]`), then finish with `ring`.

**New cards:** tactics: `unfold`; definitions: `NTGame.Q`, `NTGame.Rep`

[Full level script](../Game/Levels/Triples/L07_composeNorms.lean) · [Player proof examples and checks](../tests/fixtures/Triples/07.json)

### 7.8 · Boss: primitive Pythagorean triples

```lean
primitiveTriples (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) :
    T x y z ↔ ∃ m k, Params m k ∧ z = m ^ 2 + k ^ 2 ∧ Legs x y m k
```

**First prompt:** Split the equivalence with `constructor`.

**New cards:** definitions: `NTGame.Legs`; theorems: `NTGame.coprime_symm`, `Nat.add_comm`

[Full level script](../Game/Levels/Triples/L08_primitiveTriples.lean) · [Player proof examples and checks](../tests/fixtures/Triples/08.json)

<a id="lattice"></a>

## 8. One collision, two squares

Two points in a finite box have the same residue. Subtract them over the integers to obtain a short vector; its norm gives a representation.

### 8.1 · A prime lies strictly between consecutive squares

```lean
primeBetweenSquares (p : ℕ) (hp : p.Prime) :
    (Nat.sqrt p) ^ 2 < p ∧ p < (Nat.sqrt p + 1) ^ 2
```

**First prompt:** Split the conjunction with `constructor`. The right half is directly `nat_lt_succ_sqrt_sq {p}`.

**New cards:** definitions: `Nat.sqrt`; theorems: `NTGame.nat_sqrt_sq_le`, `NTGame.nat_lt_succ_sqrt_sq`, `NTGame.nat_sqrt_lt_self`, `NTGame.prime_one_lt`, `NTGame.prime_dvd_eq_one_or_self`

[Full level script](../Game/Levels/Lattice/L01_primeBetweenSquares.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/01.json)

### 8.2 · Two points, one residue

```lean
boxCollision (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    ∃ U V : Box (Nat.sqrt p), U ≠ V ∧ key p r U = key p r V
```

**First prompt:** Count pairs, not coordinates; the corner `(s, s)` belongs to the board. First prove `have hcard : Fintype.card (ZMod {p}) < Fintype.card (Box (Nat.sqrt {p})) := by ...`, then apply `pigeonhole_card_lt (key {p} {r})`.

**New cards:** definitions: `Fin`, `Prod`, `NTGame.Box`, `NTGame.key`, `Fintype.card`; theorems: `NTGame.fact_prime`, `NTGame.card_fin_eq`, `NTGame.card_prod_eq`, `NTGame.card_zmod_eq`, `NTGame.pigeonhole_card_lt`

[Full level script](../Game/Levels/Lattice/L02_boxCollision.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/02.json)

### 8.3 · Subtract to get a short vector

```lean
shortVector (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ (Nat.sqrt p : ℤ) ∧ |b| ≤ (Nat.sqrt p : ℤ) ∧
      (a : ZMod p) = r * (b : ZMod p)
```

**First prompt:** Start by unpacking a collision from Level 2: `obtain ⟨U, V, hne, hkey⟩ := boxCollision {p} {r}`.

**New cards:** theorems: `NTGame.fin_diff_abs_le`, `NTGame.fin_eq_of_intCast_sub_eq_zero`, `NTGame.prod_eq_of_components`, `NTGame.zmod_cast_sub_eq`

[Full level script](../Game/Levels/Lattice/L03_shortVector.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/03.json)

### 8.4 · A modular root makes p divide the norm

```lean
rootDividesNorm (d a b : ℤ) (p : ℕ) (r : ZMod p)
    (h : r ^ 2 = -(d : ZMod p)) (e : (a : ZMod p) = r * (b : ZMod p)) :
    (p : ℤ) ∣ Q d a b
```

**First prompt:** Transport `(p : ℤ) ∣ Q d a b` to `((Q d a b : ℤ) : ZMod p) = 0` using `rw [← zmod_intCast_eq_zero_iff_dvd]`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Lattice/L04_rootDividesNorm.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/04.json)

### 8.5 · Trap the multiplier

```lean
smallMultiple (p : ℕ) (hp : p.Prime) (d : ℤ) (hd : 0 < d) (h : Root d p) :
    ∃ a b m : ℤ, 0 < m ∧ m < d + 1 ∧ Q d a b = (p : ℤ) * m
```

**First prompt:** Start by installing `letI : Fact {p}.Prime := ⟨{hp}⟩`, unpacking `{h}` to get `r`, calling `shortVector {p} r`, and using `rootDividesNorm` to extract `m` with `hm : Q {d} a b = ({p} : ℤ) * m`.

**New cards:** theorems: `NTGame.sq_le_sq_of_abs_le`, `NTGame.sq_nonneg'`, `NTGame.sq_pos_of_ne_zero'`, `NTGame.mul_pos'`, `NTGame.mul_le_mul_of_nonneg_left'`, `NTGame.mul_lt_mul_of_pos_left'`, `NTGame.lt_of_mul_lt_mul_left'`, `NTGame.natCast_lt_natCast`

[Full level script](../Game/Levels/Lattice/L05_smallMultiple.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/05.json)

### 8.6 · Two squares from a single root

```lean
twoSquaresFromRoot (p : ℕ) (hp : p.Prime) (h : Root 1 p) : Rep 1 p
```

**First prompt:** Call `smallMultiple {p} {hp} 1 (by omega) {h}` and unpack `⟨a, b, m, hm0, hm2, hq⟩`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Lattice/L06_twoSquaresFromRoot.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/06.json)

### 8.7 · Boss: Fermat's two-squares theorem

```lean
twoSquaresPrime (p : ℕ) (hp : p.Prime) : Rep 1 p ↔ p = 2 ∨ p % 4 = 1
```

**First prompt:** Split the equivalence `↔` with `constructor`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Lattice/L07_twoSquaresPrime.lean) · [Player proof examples and checks](../tests/fixtures/Lattice/07.json)

<a id="cox"></a>

## 9. Cox's two doors

Separate finding a modular root from removing a multiplier of the prime. Do both for x² + 2y² and x² + 3y².

### 9.1 · Gauss's upper-half count for −2

```lean
countNegTwo (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Count p (-2) = (p / 2) / 2
```

**First prompt:** Extract primality and oddness: `have hp : {p}.Prime := fact_prime {p}` and `have hodd : {p} % 2 = 1 := prime_odd_of_ne_two {p} hp {hp2}`.

**New cards:** definitions: `NTGame.Count`; theorems: `NTGame.card_filter_Ico_iff`, `NTGame.val_neg_natCast`

[Full level script](../Game/Levels/Cox/L01_countNegTwo.lean) · [Player proof examples and checks](../tests/fixtures/Cox/01.json)

### 9.2 · Square roots of −2 modulo p

```lean
negTwoRoot (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Root 2 p ↔ p % 8 = 1 ∨ p % 8 = 3
```

**First prompt:** Install `letI : Fact {p}.Prime := ⟨{hp}⟩`, get `{p} % 2 = 1` from `prime_odd_of_ne_two`, and prove `h0 : ((-2 : ℤ) : ZMod {p}) ≠ 0` from `two_ne_zero_zmod {p} {hp2}`.

**New cards:** definitions: `legendreSym`, `IsSquare`; theorems: `NTGame.gauss_lemma_count`, `NTGame.legendreSym_eq_one_iff`, `NTGame.isSquare_iff_sq`, `NTGame.neg_one_pow_even`

[Full level script](../Game/Levels/Cox/L02_negTwoRoot.lean) · [Player proof examples and checks](../tests/fixtures/Cox/02.json)

### 9.3 · Fold the multiplier 2

```lean
halveTwoNorm (p a b : ℤ) (h : Q 2 a b = 2 * p) :
    ∃ x y : ℤ, Q 2 x y = p
```

**First prompt:** Unfold `Q` in `{h}`, deduce `{a} ^ 2 % 2 = 0` by `omega`, then use `int_sq_emod {a} 2` and `int_emod_two_cases {a}` to prove `{a} % 2 = 0`.

**New cards:** theorems: `NTGame.int_emod_two_cases`

[Full level script](../Game/Levels/Cox/L03_halveTwoNorm.lean) · [Player proof examples and checks](../tests/fixtures/Cox/03.json)

### 9.4 · Door 1: primes of the form x² + 2y²

```lean
primeFormTwo (p : ℕ) (hp : p.Prime) :
    Rep 2 p ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3
```

**First prompt:** Split the equivalence with `constructor`.

**New cards:** theorems: `NTGame.int_emod_eight_cases`, `NTGame.int_mul_emod`

[Full level script](../Game/Levels/Cox/L04_primeFormTwo.lean) · [Player proof examples and checks](../tests/fixtures/Cox/04.json)

### 9.5 · Cube roots of unity and −3

```lean
cubeRootToMinusThree (p : ℕ) (hp : p.Prime) (hc : p % 3 = 1) :
    Root 3 p
```

**First prompt:** Install `letI : Fact {p}.Prime := ⟨{hp}⟩`, witness `3 ∣ {p} - 1`, and call `subperiod` to obtain a unit `u : (ZMod {p})ˣ` with `orderOf u = 3`.

**New cards:** theorems: `NTGame.zmod_mul_eq_zero_iff`

[Full level script](../Game/Levels/Cox/L05_cubeRootToMinusThree.lean) · [Player proof examples and checks](../tests/fixtures/Cox/05.json)

### 9.6 · Eliminate m = 2 and fold m = 3

```lean
removeThreeNorm (p a b m : ℤ) (ho : p % 2 = 1) (hm : m = 2 ∨ m = 3)
    (h : Q 3 a b = p * m) : ∃ x y : ℤ, Q 3 x y = p
```

**First prompt:** Unfold `Q` in `{h}` and split `{hm} : {m} = 2 ∨ {m} = 3` with `rcases`.

**New cards:** theorems: `NTGame.int_emod_three_cases`

[Full level script](../Game/Levels/Cox/L06_removeThreeNorm.lean) · [Player proof examples and checks](../tests/fixtures/Cox/06.json)

### 9.7 · From a root of −3 to x² + 3y²

```lean
threeFromRoot (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : Root 3 p) :
    Rep 3 p
```

**First prompt:** Call `smallMultiple {p} {hp} 3 (by omega) {h}` to obtain `a, b, m` with `0 < m < 4` and `Q 3 a b = ({p} : ℤ) * m`.

**New cards:** No new cards.

[Full level script](../Game/Levels/Cox/L07_threeFromRoot.lean) · [Player proof examples and checks](../tests/fixtures/Cox/07.json)

### 9.8 · Final boss: primes of the form x² + 3y²

```lean
primeFormThree (p : ℕ) (hp : p.Prime) :
    Rep 3 p ↔ p = 3 ∨ p % 3 = 1
```

**First prompt:** Split the equivalence into necessity and sufficiency.

**New cards:** No new cards.

[Full level script](../Game/Levels/Cox/L08_primeFormThree.lean) · [Player proof examples and checks](../tests/fixtures/Cox/08.json)
