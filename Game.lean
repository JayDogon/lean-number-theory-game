import Game.Levels.FirstSteps
import Game.Levels.Divisors
import Game.Levels.Euclid
import Game.Levels.Escape
import Game.Levels.Clock
import Game.Levels.Triples
import Game.Levels.Lattice
import Game.Levels.Progressions
import Game.Levels.Cox
import Game.Rewards.Euclid
import Game.Rewards.Escape
import Game.Rewards.Triples
import Game.Rewards.Progressions
import Game.Rewards.Cox
import Game.Assets

/-! # The prime atlas

Entry point of the game: imports every completed world, declares the cover edges of the
world map and runs `MakeGame`, which checks all levels and emits `.lake/gamedata`.
-/

Title "The prime atlas"
Introduction "
Nine worlds of number theory, proved one typed step at a time.

Pick the first world, **First steps**. It assumes you know what a natural number and a
proof are, and nothing at all about Lean: the text tells you where to type, what to type
and what the screen means. Every later world only uses tools you earned earlier.
"

Conclusion "
You have proved when a prime is $x^2+y^2$, $x^2+2y^2$ and $x^2+3y^2$, from the definition
of divisibility upwards. The atlas ends where Cox's book begins.
"

Info "
**The prime atlas** — a local Lean 4 number theory game built on the official Lean Game
engine (lean4game `v4.36.0`, Mathlib `v4.36.0`). AI-assisted build (T160 Stage 2).

Progress is stored in this browser under the address you are playing at.
"

Dependency FirstSteps → Divisors
Dependency Divisors → Euclid
Dependency Euclid → Escape
Dependency Euclid → Clock
Dependency Escape → Progressions
Dependency Clock → Progressions
Dependency Euclid → Triples
Dependency Clock → Lattice
Dependency Triples → Lattice
Dependency Lattice → Cox

Languages "en"
CaptionShort "Divisibility to Cox's two doors, one tactic at a time."
CaptionLong "Nine worlds and 62 levels from the definition of divisibility to the primes of the form x²+3y². No prior Lean needed."

MakeGame
