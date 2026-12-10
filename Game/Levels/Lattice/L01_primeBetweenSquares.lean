import Game.Levels.Clock
import Game.Levels.Triples
import Game.Lib.BoxTools
import Game.Doc.LatticeCards

World "Lattice"
Level 1
Title "A prime lies strictly between consecutive squares"

Introduction "
Welcome to **One collision, two squares**. Our goal in this world is Fermat's two-squares
theorem: a prime `p` is `a ^ 2 + b ^ 2` precisely when `p = 2` or `p % 4 = 1`.

We will prove it using **Thue's finite-box argument**: given a modular root `r` of `-1`,
place `p + 1` or more grid points `(i, j)` in a square box `{0, …, s} × {0, …, s}` where
`s = Nat.sqrt p`. Two distinct points must share the same residue `i - r * j` modulo `p`.
For `p = 13` and `r = 5`, `s = 3`, the box `{0, 1, 2, 3} × {0, 1, 2, 3}` has `16 > 13`
points, `(0, 0)` and `(2, 3)` collide (`0 - 5·0 ≡ 2 - 5·3 (mod 13)`), and their difference
gives `2^2 + 3^2 = 13`.

The engine needs **both** inequalities to be **strict**:

    (Nat.sqrt p) ^ 2 < p ∧ p < (Nat.sqrt p + 1) ^ 2

Why must the left inequality be strict? Later we bound `a ^ 2 + d * b ^ 2 ≤ (1 + d) * s ^ 2`
and want `< (1 + d) * p`; a weak inequality `≤` would allow an extra spurious multiple
`m = d + 1` at the endpoint!

You have five **Library** cards:
* `nat_sqrt_sq_le p : (Nat.sqrt p) ^ 2 ≤ p`
* `nat_lt_succ_sqrt_sq p : p < (Nat.sqrt p + 1) ^ 2`
* `prime_one_lt p hp : 1 < p`
* `nat_sqrt_lt_self p h : Nat.sqrt p < p` (for `1 < p`)
* `prime_dvd_eq_one_or_self p d hp hd : d = 1 ∨ d = p`

Split the conjunction with `constructor`. For the left half, rule out `(Nat.sqrt p) ^ 2 = p`
using `by_cases`: if equality held, then `Nat.sqrt p ∣ p` (witness `Nat.sqrt p`), forcing
`Nat.sqrt p = 1` or `Nat.sqrt p = p` — neither is possible for `p > 1`.
"

/-- Every prime `p` satisfies `(Nat.sqrt p) ^ 2 < p` and `p < (Nat.sqrt p + 1) ^ 2`. -/
TheoremDoc NTGame.primeBetweenSquares as "primeBetweenSquares" in "Proved here"

namespace NTGame

/-- A prime lies strictly between `(Nat.sqrt p)^2` and `(Nat.sqrt p + 1)^2`. -/
Statement primeBetweenSquares (p : ℕ) (hp : p.Prime) :
    (Nat.sqrt p) ^ 2 < p ∧ p < (Nat.sqrt p + 1) ^ 2 := by
  Hint "Split the conjunction with `constructor`. The right half is directly
  `nat_lt_succ_sqrt_sq {p}`."
  constructor
  · Hint "Start with `have hle : (Nat.sqrt {p}) ^ 2 ≤ {p} := nat_sqrt_sq_le {p}` and rule
    out equality using `by_cases heq : (Nat.sqrt {p}) ^ 2 = {p}`."
    have hle : (Nat.sqrt p) ^ 2 ≤ p := nat_sqrt_sq_le p
    by_cases heq : (Nat.sqrt p) ^ 2 = p
    · Hint "Assuming `{heq} : (Nat.sqrt {p}) ^ 2 = {p}`, show `Nat.sqrt {p} ∣ {p}` with
      witness `Nat.sqrt {p}`, then split using `prime_dvd_eq_one_or_self`."
      Hint (hidden := true) "
      exfalso
      have hdvd : Nat.sqrt {p} ∣ {p} := ⟨Nat.sqrt {p}, by
        calc {p} = (Nat.sqrt {p}) ^ 2 := by rw [{heq}]
          _ = Nat.sqrt {p} * Nat.sqrt {p} := by ring⟩
      have h1lt : 1 < {p} := prime_one_lt {p} {hp}
      have hlt : Nat.sqrt {p} < {p} := nat_sqrt_lt_self {p} h1lt
      rcases prime_dvd_eq_one_or_self {p} (Nat.sqrt {p}) {hp} hdvd with h1 | hp'
      · rw [h1] at {heq}
        omega
      · omega"
      exfalso
      have hdvd : Nat.sqrt p ∣ p := ⟨Nat.sqrt p, by
        calc p = (Nat.sqrt p) ^ 2 := by rw [heq]
          _ = Nat.sqrt p * Nat.sqrt p := by ring⟩
      have h1lt : 1 < p := prime_one_lt p hp
      have hlt : Nat.sqrt p < p := nat_sqrt_lt_self p h1lt
      rcases prime_dvd_eq_one_or_self p (Nat.sqrt p) hp hdvd with h1 | hp'
      · rw [h1] at heq
        omega
      · omega
    · Hint "Since `(Nat.sqrt {p}) ^ 2 ≤ {p}` and `(Nat.sqrt {p}) ^ 2 ≠ {p}`, `omega` finishes."
      omega
  · Hint "The upper strict inequality is the library card `nat_lt_succ_sqrt_sq {p}`."
    exact nat_lt_succ_sqrt_sq p

end NTGame


Conclusion "
Every prime sits strictly inside `((Nat.sqrt p) ^ 2, (Nat.sqrt p + 1) ^ 2)`:

* The **upper** strict bound `p < (s + 1) ^ 2` guarantees that the `(s + 1) × (s + 1)` box
  has strictly more points than `ZMod p` — driving pigeonhole in Level 2.
* The **lower** strict bound `s ^ 2 < p` will eliminate the endpoint multiple `m = d + 1`
  in Level 5.
"

NewDefinition Nat.sqrt
NewTheorem NTGame.nat_sqrt_sq_le NTGame.nat_lt_succ_sqrt_sq NTGame.nat_sqrt_lt_self
  NTGame.prime_one_lt NTGame.prime_dvd_eq_one_or_self
