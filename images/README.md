Original diagrams for the game (lattice, clock, halves), copied by `MakeGame` into
`.lake/gamedata/images/` and referenced from level text as `images/<name>.svg`.

This folder is also a build input: `lakefile.lean` hashes it (`makeGameInputs`), so it must
exist and contain at least one file for the build to be reproducible from one run to the next.
