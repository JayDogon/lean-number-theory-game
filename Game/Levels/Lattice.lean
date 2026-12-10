import Game.Levels.Lattice.L01_primeBetweenSquares
import Game.Levels.Lattice.L02_boxCollision
import Game.Levels.Lattice.L03_shortVector
import Game.Levels.Lattice.L04_rootDividesNorm
import Game.Levels.Lattice.L05_smallMultiple
import Game.Levels.Lattice.L06_twoSquaresFromRoot
import Game.Levels.Lattice.L07_twoSquaresPrime

World "Lattice"
Title "One collision, two squares"

Introduction "
![Thue's box for p = 13 and r = 5: the 4 × 4 grid of points (i, j) with 0 ≤ i, j ≤ 3 carries only 13 keys i − 5j mod 13, so (3, 0) and (0, 2) share key 3; their difference (3, −2) gives 3² + 2² = 13.](images/box-13.svg)

*Figure: Thue's box for p = 13 with r = 5 (5² ≡ −1). Sixteen grid points, thirteen possible keys `i − r·j mod 13`, so two points collide: (3, 0) and (0, 2) both have key 3, and their difference (3, −2) satisfies 3² + 2² = 13.*

One finite-box collision, one pair of signed coordinate differences, and Fermat's
two-squares theorem falls out without Gaussian unique factorization or infinite descent.

Seven levels: trap a prime strictly between consecutive squares, apply pigeonhole to Thue's
`(s + 1) × (s + 1)` grid, subtract the colliding points to get a short integer vector, turn
a modular root of `-d` into a small multiple `Q d a b = p * m` with `0 < m < d + 1`, and
close the `d = 1` classification for primes.
"
