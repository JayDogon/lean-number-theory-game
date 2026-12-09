# Engine patches

Narrow diffs applied to the pinned `lean4game` checkout (`v4.36.0`,
`8e19f0f298cf34654a5c7d68482987b44296e010`) inside the image before anything is built.
`apply.sh` applies `*.patch` in name order and records `engine-patches.sha256` in the
checkout; `scripts/check-pins.sh` asserts the running game was built against it.

## 0001-strict-check-adapter.patch (`server/lean/GameServer/Runner.lean`)

The stock strict check (`findForbiddenTactics`) only sees identifiers that resolve *as
written*, so dot notation on hypotheses (`hp.dvd_mul`) and projections of theorems
(`Nat.dvd_one.mp`) bypass the inventory. The adapter elaborates the player's proof
synchronously (`Elab.async := false`) and then walks the info trees of the player's own
identifier / projection / `@`-terms (only syntax between the Runner's `startPos` and
`endPos`), collecting the theorem constants each one *elaborated to*. Every such theorem
must be available, enabled and unlocked in the level, with the same three messages the
stock check uses; the level's own statement is refused as structural recursion. Only
`thmInfo` constants are gated (definitions, structure projections such as `Iff.mp` and the
structural theorems `Eq.symm`, `Iff.symm`, `Or.elim`, … are never gated), the internals of
approved tactics and library lemmas are not inspected, and difficulty 0 is unchanged.
Evidence: the `"engine": "adapter"` spoilers in `tests/fixtures` (replayed with
`NTGAME_REQUIRE_ADAPTER=1`) plus the full positive replay, which must stay clean.
AI-assisted (T160 Stage 2).
