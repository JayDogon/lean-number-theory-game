# Level fixtures

One file per level: `tests/fixtures/<World>/<NN>.json` (`NN` two digits, ledger order).
`scripts/replay-levels.sh` sends every script below through the real proof server
(`POST /api/lean/instances/:id/check`) at **difficulty 2** with **`inventory: []`**, i.e. with
exactly the cards the engine unlocks along the legal minimal path (predecessor worlds and
earlier levels of the same world; nothing from siblings or later levels).

```json
{
  "world": "Divisors",
  "level": 3,
  "statement": "NTGame.twoSubtractions",
  "positive": [
    {"name": "reference", "steps": ["constructor", "· intro h\n  omega", "· ring"]},
    {"name": "renamed hypotheses / alternate route", "steps": ["constructor", "· intro hle\n  omega", "· push_cast\n  ring"]},
    {"name": "term proof", "steps": ["exact ⟨fun h => by omega, by ring⟩"]}
  ],
  "negative": [
    {"name": "unfinished", "steps": ["constructor"], "expect": "incomplete"},
    {"name": "wrong move", "steps": ["constructor", "· rfl"], "expect": "error"}
  ],
  "spoilers": [
    {"name": "qualified shortcut", "steps": ["exact ⟨Nat.sub_eq_zero_of_le, by ring⟩"], "expect": "error", "rejects": "Nat.sub_eq_zero_of_le"},
    {"name": "solver on open task", "steps": ["constructor <;> simp"], "expect": "error", "rejects": "simp"}
  ]
}
```

Rules:

* `steps`: one string per Typewriter submission; a multi-line step keeps its own newlines
  and indentation (what a player would type with Shift+Enter).
* Every `positive` script must come back `completed: true` with no error or warning
  diagnostics. Each level needs the reference proof (the `Statement` body without
  `Hint`/`Branch`), one alternate with renamed hypotheses or a different route, and one
  term-style proof (`exact ⟨…⟩`, `fun`, `.mp` …) where the statement allows it.
* `negative`: `"incomplete"` means the script must *not* complete and may be error-free
  (a hole, a missing bullet); `"error"` means at least one error diagnostic and no
  completion.
* `spoilers`: the level's own deny list from the design (and `policy/spoilers.json`);
  `rejects` is the tactic or theorem name the engine must name in its message. Each
  spoiler must *also* close the level in the test-only unrestricted context
  (`Test/Spoilers.lean` imports the level and proves the statement with it), so the test is
  not vacuous.
* Hypothesis names in the scripts are the ones displayed by the engine for a fresh player,
  i.e. the names in the `Statement` signature.

## Additional entry kinds (2026-12-07)

* `barriers`: scripts whose tactic or lemma is **not imported** in this world (e.g. `tauto`,
  `aesop` in World 1). They must fail at difficulty 2 *and* at difficulty 0; if one ever
  completes at difficulty 0 the import leaked and the entry must become a named spoiler.
* a spoiler with `"engine": "adapter"` is a dot-projection shortcut (`hp.dvd_mul.mp h`,
  `Nat.dvd_one.mp`) that the stock Runner cannot see. The replay reports these separately as a
  shortcut the stock Runner cannot see; since r2 the strict-check adapter engine patch refuses
  them and they count towards a clean level like any spoiler (`NTGAME_REQUIRE_ADAPTER=0` only
  reports them, for runs against the stock engine).
* spoilers are only meaningful when they really prove the level unrestricted: the replay
  re-runs every spoiler at difficulty 0 and fails the fixture if it does not complete there.
* `expect: "incomplete"` is the truthful expectation when a wrong move leaves goals open
  without a severity-1 diagnostic (e.g. `ring` falling back to `ring_nf`).
