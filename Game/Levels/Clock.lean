import Game.Levels.Clock.L01_sameClock
import Game.Levels.Clock.L02_moveUnits
import Game.Levels.Clock.L03_fermat
import Game.Levels.Clock.L04_orderDivides
import Game.Levels.Clock.L05_onlySigns
import Game.Levels.Clock.L06_minusOneForcesFour
import Game.Levels.Clock.L07_subperiod
import Game.Levels.Clock.L08_minusOneClock

World "Clock"
Title "The modular clock"

Introduction "
![The 13-hour clock: 5·5 = 25 and 8·8 = 64 both land on hour 12, which is −1, so −1 has a square root modulo 13.](images/clock-13.svg)

*Figure: the 13-hour clock. The squares of 5 and of 8 land on hour 12 = −1, so −1 is a square modulo 13 (13 % 4 = 1); on the 7-hour clock no square lands on 6 = −1.*

Arithmetic modulo `m` wraps the integers onto a finite clock `ZMod m`. When the modulus `p`
is prime, the nonzero hours form a finite group `(ZMod p)ˣ` of size `p - 1` whose structure
governs Fermat's Little Theorem, multiplicative orders, and square roots modulo `p`.

Eight levels. You will connect modular equality to divisibility, prove Fermat's Little
Theorem by permuting the units, show multiplicative order divides every annihilating
exponent, and characterize exactly which primes `p` admit a square root of `-1` modulo `p`.
"
