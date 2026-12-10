import Game.Levels.Cox.L01_countNegTwo
import Game.Levels.Cox.L02_negTwoRoot
import Game.Levels.Cox.L03_halveTwoNorm
import Game.Rewards.Cox
import Game.Levels.Cox.L04_primeFormTwo
import Game.Levels.Cox.L05_cubeRootToMinusThree
import Game.Levels.Cox.L06_removeThreeNorm
import Game.Levels.Cox.L07_threeFromRoot
import Game.Levels.Cox.L08_primeFormThree

World "Cox"
Title "Cox's two doors"

Introduction "
Eight levels unlocking primes of the form `x ^ 2 + 2 * y ^ 2` and `x ^ 2 + 3 * y ^ 2`. Each
door has two locks: **reciprocity** (finding a square root of `-d` modulo `p` via Gauss's lemma
or cube roots of unity) and **descent** (folding the small norm multiple from `smallMultiple`
down to `1`). At the end, the counterexample `p = 3, d = 5` shows precisely where elementary
descent stops and class field theory begins.
"
