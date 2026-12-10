# Releases (early access)

A release is an **immutable** local image built from a git commit, never from the working
tree:

```sh
scripts/release.sh build r1          # clean tree required; builds ntgame:ea-<date>-r1 from `git archive HEAD`
scripts/ea-test.sh ntgame:ea-<date>-r1   # isolated test instance on 127.0.0.1:3003: smoke, strict replay, browser packet, restart
scripts/release.sh promote ntgame:ea-<date>-r1   # verifies against policy/levels.json + the evidence, then writes release/CURRENT
```

`release/<tag>.lock` records the pin tuple, image ID, git commit and level counts of every
candidate; `release/CURRENT` names the one players run. `./play.sh` runs exactly that image
by ID (container `ntgame-play`, player URL `http://127.0.0.1:3000/g/local/lean-number-theory-game`),
never builds, and never replaces a running game: a newer `CURRENT` is picked up only by
`./play.sh --upgrade`, which shows what changes and asks first.

Progress lives in the browser under that fixed origin, keyed by world and level IDs listed in
`policy/levels.json`. IDs are permanent and releases are append-only, so a later release
keeps all saved progress; `scripts/release.sh verify` refuses an image whose worlds are not
the leading worlds of the policy with exactly the listed level IDs.

Dev and test instances (`scripts/dev.sh`, `scripts/ea-test.sh`) use other container names
and ports 3001 (dev) and 3003 (test), so they never touch the player's game.
