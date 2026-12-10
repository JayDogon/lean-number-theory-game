import GameApi
import Game.Doc

/-!
Imported by every level. Keeps the *earliest* documentation (`Game.Doc`) and the engine
API; mathematical support modules (`Game.Lib.*`) are imported by the worlds that use them,
never here, so that no early module can register a future result.
-/
