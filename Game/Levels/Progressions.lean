import Game.Levels.Progressions.L01_minusProduct
import Game.Levels.Progressions.L02_minusFactor
import Game.Levels.Progressions.L03_newMinusFactor
import Game.Levels.Progressions.L04_threeFour
import Game.Levels.Progressions.L05_fiveSix
import Game.Levels.Progressions.L06_oneFour

World "Progressions"
Title "Primes with a return address"

Introduction "
World 4 proved there are infinitely many primes altogether. Here you prove unboundedness —
and hence infinitude — for three individual residue classes: `3 mod 4`, `5 mod 6`, and
`1 mod 4`.

Six levels. The first five use an elementary minus-one extraction (which works mod 4 and 6
and fails mod 8); the boss switches mechanisms completely and uses World 5's `minusOneClock`
to force every prime factor of `(2 * n!)² + 1` into `1 mod 4`.
"
