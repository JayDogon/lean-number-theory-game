# The prime atlas

A local Lean 4 number theory game: nine worlds and 62 levels, from the definition of
divisibility to the primes of the form x² + y², x² + 2y² and x² + 3y². It runs on the
official Lean Game engine ([lean4game](https://github.com/leanprover-community/lean4game)
`v4.36.0`) with Mathlib `v4.36.0`, inside Docker, on this machine only.

*AI-assisted game and documentation.*

**[World map and level design script](docs/LEVEL-DESIGN.md)** (spoilers): all nine worlds, their prerequisites, all 62 goals, teaching prompts and unlocks, with links to the complete playable Lean scripts and proof examples.

## First run from GitHub

This repository contains the game source, not a prebuilt Docker image. The image ID in
`release/CURRENT` identifies a build on the original test machine; cloning this repository
does not install that image. On Linux x86-64 with Docker, Git and Python 3, from a clean
checkout, build and play a local copy as follows. The first build needs network access
for the pinned engine, toolchain, npm dependencies and Mathlib cache.

```sh
# Select CPU IDs available to Docker. These example settings use only CPU 0;
# change them if your Docker daemon restricts CPU affinity to a different set.
export NTGAME_CPUSET=0 NTGAME_CPUS=1
tag="ntgame:local-$(git rev-parse --short HEAD)"
docker build --target play --build-arg CPUSET="$NTGAME_CPUSET" \
  --build-arg JOBS="$NTGAME_CPUS" -f docker/Dockerfile -t "$tag" .
NTGAME_IMAGE="$tag" ./play.sh
```

The same `NTGAME_IMAGE="$tag" ./play.sh` reopens the locally built game without rebuilding.
By default it serves only `http://127.0.0.1:3000/g/local/lean-number-theory-game`.
Use the same address and browser profile to resume a proof. No hosted instance or GitHub login
is needed to play.

## Play

```sh
./play.sh            # starts (or resumes) the game from the current release, prints the URL
./play.sh --headless # same, without trying to open a browser
./play.sh --status   # is the game running, and which release is it?
./play.sh --stop     # stop it (progress stays in your browser)
./play.sh --upgrade  # opt in to the newer release named in release/CURRENT
```

`play.sh` runs the immutable release image recorded in `release/CURRENT` (see
`release/README.md`); it never builds from the working tree and never replaces a running
game on its own. Needs Docker (`docker info` must work for your user) and a free port 3000.
Starting takes about a minute (the first proof check loads Mathlib once) and works offline.
Open

    http://127.0.0.1:3000/g/local/lean-number-theory-game

Keep exactly that address: the browser stores your progress under it (`localStorage`,
key `game_progress`); `localhost` or another port is a different, empty game. Nothing is
published outside the machine (the container listens on `127.0.0.1` only). Ctrl-C in the
terminal that started it, or `./play.sh --stop`, stops only this game's container.

## Progress: reset, export, import

Progress lives in your browser, not in the container. The engine's navigation menu offers
**Download** (saves your progress as a JSON file), **Upload** (restores one) and **Erase**
(fresh start). To keep several players apart, use
different browser profiles.

## How the game is played

Each level shows a *context* (what you have) above the line and a *goal* (what to prove)
after `⊢`. You type one move at a time into the box and press Enter (Shift+Enter inserts a
line; multi-line moves keep their continuation lines indented). The moves are real Lean 4
tactics; the cards on the right list the ones you have unlocked, the theorems you proved and
the library facts you were given. **Raw** mode shows the whole proof as text. Hints appear
under the goal when they match your current state; the light-bulb reveals hidden hints.

The game runs at difficulty 2: a move using a tactic or theorem you have not unlocked is
rejected with a message, and the level does not count as solved. There is no timer, no
score and no penalty for a wrong move: edit the red step and submit again.

## Proof conventions (for readers of the source)

* `Game/Levels/<World>/L<NN>_<name>.lean`: one file per level, exactly in ledger order.
  The reference proof is the body of `Statement <name> ... := by`; `Hint`/`Branch` inside
  it are author annotations, not player input. `lake build` kernel-checks every level.
* `Game/Lib/*.lean`: support facts handed to the player as *Library* cards; never a level's
  conclusion. `Game/Rewards/*.lean`: corollaries of earned theorems.
* `policy/levels.json`: expected world graph and permanent level IDs. The level sources define
  the unlock schedule. `tests/fixtures/<World>/<NN>.json`: the player steps replayed by
  `scripts/replay-levels.sh` (one positive proof, one unfinished or wrong one, and the
  known spoilers, each at difficulty 2 with the minimal legal inventory).
* No `sorry`, `admit`, new axioms or imported solutions; `scripts/check-axioms.sh` lists
  the axioms of every statement, reward and helper.

## Verify (release gate)

```sh
scripts/release.sh build r1                 # immutable candidate from git HEAD (clean tree)
./verify.sh ntgame:ea-<date>-r1             # all gates against that image; writes build/verify-report.md
scripts/release.sh promote ntgame:ea-<date>-r1   # only after the gates: points release/CURRENT at it
```

Gates: pin tuple of the image (`scripts/check-pins.sh`), axiom audit of every statement and
helper (`scripts/check-axioms.sh`), exported signatures and edge cases (`Test/Contracts.lean`
via `scripts/check-contracts.sh`), then `scripts/ea-test.sh`: an isolated instance of the
image on `127.0.0.1:3003` runs the live API checks, the strict replay of every fixture
(`scripts/replay-levels.sh`: difficulty 2 with the minimal earned inventory; spoilers must be
refused by name and must really prove the level at difficulty 0), the fresh-profile browser
packet and a restart/resume check; finally the content check against `policy/levels.json`
(`scripts/release.sh verify`). The author loop (`scripts/dev.sh`, port 3001) keeps a
long-lived container for incremental `lake build`.

## Pins

See `docker/versions.lock` (host commit, GameServer tree, Mathlib, toolchain, base image
digest, engine-patch hash). The game depends on the Lean package of the engine checkout
(`../leangame/server/lean`) so that the Node host and the Lean checker are one commit.
`lake exe cache get` must deliver the prebuilt Mathlib; the build fails rather than
compile Mathlib from source.

## Licences

Game content: Apache-2.0 (`LICENSE`). The engine is GPL-3.0; see `THIRD_PARTY_NOTICES.md`.
