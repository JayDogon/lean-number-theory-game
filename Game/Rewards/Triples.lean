import Game.Levels.Triples

/-! # Earned corollaries for World 7 (`Triples`)

Ordinary proved corollaries derived from completed World 7 levels without circular imports.
-/

namespace NTGame

/-- Composition of norms preserves representation by `Q d`: if `M` and `N` are represented by
`x ^ 2 + d * y ^ 2`, then so is `M * N`. -/
theorem rep_mul (d : ℤ) (M N : ℕ) (hM : Rep d M) (hN : Rep d N) : Rep d (M * N) := by
  obtain ⟨a, b, hab⟩ := hM
  obtain ⟨c, e, hce⟩ := hN
  refine ⟨a * c - d * b * e, a * e + b * c, ?_⟩
  rw [← composeNorms d a b c e, hab, hce, ← natCast_mul_eq M N]

end NTGame
