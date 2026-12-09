import Game.Levels.Euclid.L03_bezout

World "Euclid"
Level 4
Title "Coprime cancellation"

Introduction "
If `a` and `b` are **coprime** (`a.Coprime b`, which *means* `Nat.gcd a b = 1`) and `a`
divides the product `b * c`, then `a` divides `c`. Bézout makes this a one-line computation
in `ℤ`: from `1 = s * a + t * b`,

    c = (s * c) * a + t * (b * c),

and `a` divides both terms on the right (`a ∣ a` trivially, `a ∣ b * c` by assumption), so
`linearCombo` with the coefficients `s * c` and `t` finishes. This is exactly why Bézout had
to allow **signed** coefficients.

Two cast cards move between `ℕ` and `ℤ`:

* `natCast_dvd_natCast_iff a b : (a : ℤ) ∣ (b : ℤ) ↔ a ∣ b` (use `Iff.mpr` to go to `ℤ`,
  `Iff.mp` to come back),
* `natCast_mul_eq a b : ((a * b : ℕ) : ℤ) = (a : ℤ) * (b : ℤ)`,

and two more of the same family for later worlds: `natCast_add_eq` (casts of sums) and
`natCast_inj_iff` (equal casts, equal naturals).

Start with `obtain ⟨s, t, hst⟩ := bezout a b`, then turn `h` into the equation
`Nat.gcd a b = 1` with `have hg : Nat.gcd a b = 1 := h` (the two are the same statement by
definition) and rewrite it into `hst`.
"

/-- If `a.Coprime b` and `a ∣ b * c`, then `a ∣ c`. -/
TheoremDoc NTGame.cancelCoprime as "cancelCoprime" in "Proved here"

namespace NTGame

/-- A number coprime to `b` that divides `b * c` divides `c`. -/
Statement cancelCoprime (a b c : ℕ) (h : a.Coprime b) (hd : a ∣ b * c) : a ∣ c := by
  Hint "Get Bézout coefficients for `{a}` and `{b}`: `obtain ⟨s, t, hst⟩ := bezout {a} {b}`."
  obtain ⟨s, t, hst⟩ := bezout a b
  Hint "`{h} : {a}.Coprime {b}` is by definition `Nat.gcd {a} {b} = 1`:
  `have hg : Nat.gcd {a} {b} = 1 := {h}`, then `rw [hg] at {hst}` and `push_cast at {hst}`."
  Hint (hidden := true) "After `rw [hg] at {hst}` the cast `↑1` appears; `push_cast at {hst}`
  (or `rw [natCast_one_eq] at {hst}`) turns it into `1`."
  have hg : Nat.gcd a b = 1 := h
  rw [hg] at hst
  push_cast at hst
  Hint "Move `{hd}` to `ℤ`: `have hdz : ({a} : ℤ) ∣ (({b} * {c} : ℕ) : ℤ) :=
  Iff.mpr (natCast_dvd_natCast_iff {a} ({b} * {c})) {hd}`, then `rw [natCast_mul_eq] at hdz`."
  have hdz : (a : ℤ) ∣ ((b * c : ℕ) : ℤ) := Iff.mpr (natCast_dvd_natCast_iff a (b * c)) hd
  rw [natCast_mul_eq] at hdz
  Hint "Now `{hst} : 1 = {s} * ↑{a} + {t} * ↑{b}` and `{hdz} : ↑{a} ∣ ↑{b} * ↑{c}`. Also
  `↑{a} ∣ ↑{a}` with witness `1`. Combine with `linearCombo` using the coefficients
  `{s} * ↑{c}` and `{t}`."
  Hint (hidden := true) "
  have haz : ({a} : ℤ) ∣ ({a} : ℤ) := ⟨1, by ring⟩
  have hlin := linearCombo ({a} : ℤ) ({a} : ℤ) (({b} : ℤ) * ({c} : ℤ)) ({s} * ({c} : ℤ)) {t} haz {hdz}
  have hc : ({c} : ℤ) = {s} * ({c} : ℤ) * ({a} : ℤ) + {t} * (({b} : ℤ) * ({c} : ℤ)) := by
    calc ({c} : ℤ) = 1 * ({c} : ℤ) := by ring
      _ = ({s} * ({a} : ℤ) + {t} * ({b} : ℤ)) * ({c} : ℤ) := by rw [{hst}]
      _ = {s} * ({c} : ℤ) * ({a} : ℤ) + {t} * (({b} : ℤ) * ({c} : ℤ)) := by ring
  rw [← hc] at hlin
  exact Iff.mp (natCast_dvd_natCast_iff {a} {c}) hlin"
  have haz : (a : ℤ) ∣ (a : ℤ) := ⟨1, by ring⟩
  have hlin := linearCombo (a : ℤ) (a : ℤ) ((b : ℤ) * (c : ℤ)) (s * (c : ℤ)) t haz hdz
  Hint "`{hlin}` says `↑{a}` divides `{s} * ↑{c} * ↑{a} + {t} * (↑{b} * ↑{c})`. Show that this
  expression *is* `↑{c}` (multiply `{hst}` by `↑{c}`), rewrite, and come back to `ℕ` with
  `Iff.mp (natCast_dvd_natCast_iff {a} {c})`."
  have hc : (c : ℤ) = s * (c : ℤ) * (a : ℤ) + t * ((b : ℤ) * (c : ℤ)) := by
    calc (c : ℤ) = 1 * (c : ℤ) := by ring
      _ = (s * (a : ℤ) + t * (b : ℤ)) * (c : ℤ) := by rw [hst]
      _ = s * (c : ℤ) * (a : ℤ) + t * ((b : ℤ) * (c : ℤ)) := by ring
  rw [← hc] at hlin
  exact Iff.mp (natCast_dvd_natCast_iff a c) hlin

end NTGame

Conclusion "
`cancelCoprime` is the engine of unique factorisation: being coprime lets you cancel a
factor out of a divisibility. Note what was *not* used: no list of prime factors, no
`Nat.Coprime.dvd_of_dvd_mul_left` from the library. Only Bézout, `linearCombo`, and the two
cast cards.

Next, primes: a prime is coprime to everything it does not divide.
"

NewTheorem NTGame.natCast_dvd_natCast_iff NTGame.natCast_mul_eq NTGame.natCast_add_eq NTGame.natCast_inj_iff
