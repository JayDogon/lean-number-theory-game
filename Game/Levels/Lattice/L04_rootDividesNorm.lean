import Game.Levels.Lattice.L03_shortVector

World "Lattice"
Level 4
Title "A modular root makes p divide the norm"

Introduction "
Recall the binary quadratic form from World 7:

    Q d a b := a ^ 2 + d * b ^ 2

Suppose `r : ZMod p` satisfies `r ^ 2 = -(d : ZMod p)` and `(a : ZMod p) = r * (b : ZMod p)`.
Then in `ZMod p`,

    a ^ 2 + d * b ^ 2 = (r * b) ^ 2 + d * b ^ 2 = (r ^ 2 + d) * b ^ 2 = 0

so `(p : ℤ) ∣ Q d a b` by the zero-cast card `zmod_intCast_eq_zero_iff_dvd` from World 5.

Notice what is **not** assumed here: `p` need not be prime, and `d` need not be positive!
This is a pure ring identity in `ZMod p` for any modulus `p : ℕ` and any signed integer
`d : ℤ`.
"

/-- If `r ^ 2 = -(d : ZMod p)` and `(a : ZMod p) = r * (b : ZMod p)`, then `(p : ℤ) ∣ Q d a b`. -/
TheoremDoc NTGame.rootDividesNorm as "rootDividesNorm" in "Proved here"

namespace NTGame

/-- A modular root of `-d` turns `a ≡ r * b (mod p)` into `(p : ℤ) ∣ Q d a b`. -/
Statement rootDividesNorm (d a b : ℤ) (p : ℕ) (r : ZMod p)
    (h : r ^ 2 = -(d : ZMod p)) (e : (a : ZMod p) = r * (b : ZMod p)) :
    (p : ℤ) ∣ Q d a b := by
  Hint "Transport `(p : ℤ) ∣ Q d a b` to `((Q d a b : ℤ) : ZMod p) = 0` using
  `rw [← zmod_intCast_eq_zero_iff_dvd]`."
  rw [← zmod_intCast_eq_zero_iff_dvd]
  Hint "Unfold `Q`, push the integer cast inside the sum and product with `push_cast`,
  substitute `{e}`, and finish with `calc` and `ring`."
  Hint (hidden := true) "
  unfold Q
  push_cast
  rw [{e}]
  calc ({r} * ({b} : ZMod {p})) ^ 2 + ({d} : ZMod {p}) * ({b} : ZMod {p}) ^ 2
      = ({r} ^ 2 + ({d} : ZMod {p})) * ({b} : ZMod {p}) ^ 2 := by ring
    _ = (-({d} : ZMod {p}) + ({d} : ZMod {p})) * ({b} : ZMod {p}) ^ 2 := by rw [{h}]
    _ = 0 := by ring"
  unfold Q
  push_cast
  rw [e]
  calc (r * (b : ZMod p)) ^ 2 + (d : ZMod p) * (b : ZMod p) ^ 2
      = (r ^ 2 + (d : ZMod p)) * (b : ZMod p) ^ 2 := by ring
    _ = (-(d : ZMod p) + (d : ZMod p)) * (b : ZMod p) ^ 2 := by rw [h]
    _ = 0 := by ring

end NTGame


Conclusion "
That clean ring calculation connects modular roots to quadratic norms for **every** integer
`d` — `d = 1` here, and `d = 2, 3` in World 9.

Next you combine Levels 1, 3, and 4 to trap the quotient `m = Q d a b / p` strictly between
`0` and `d + 1`.
"
