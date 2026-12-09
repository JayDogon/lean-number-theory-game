import Lake
open Lake DSL

/-!
# The prime atlas — Lake configuration

The game builds against the *pinned* engine checkout that lives next to it
(`../leangame/server/lean`, i.e. lean4game `v4.36.0`, see `docker/Dockerfile` and
`docker/versions.lock`). It never resolves the GameServer from a remote clone, so the Lean
side of the engine and the Node host are always the same commit (plus the audited patches
under `engine-patches/`).
-/

-- Using this assumes that each dependency has a tag of the form `v4.X.0`.
def leanVersion : String := s!"v{Lean.versionString}"

/-- The GameServer package of the engine checkout next to the game. -/
def LocalGameServer : Dependency := {
  name := `GameServer
  scope := "hhu-adam"
  src? := DependencySrc.path "../leangame/server/lean"
  version := .none
  opts := ∅
}

open Lean in
#eval (do
  modifyEnv (fun env => Lake.packageDepAttr.ext.addEntry env ``LocalGameServer)
  : Elab.Command.CommandElabM Unit)

require "leanprover-community" / mathlib @ git leanVersion

package Game where
  /- Mathlib `v4.36.0` declares its library as requiring the module system; game files are
  ordinary (non-`module`) files, as in the upstream skeleton and NNG. Without this, Lake warns
  at every Mathlib import and the warning-free build gate would fail. -/
  allowNonModules := true
  /- Used in all cases. -/
  leanOptions := #[
    /- linter warnings might block the player. (IMPORTANT) -/
    ⟨`linter.all, false⟩,
    /- to display the values of let declarations, like `:= 42` (IMPORTANT)  -/
    ⟨`pp.showLetValues, true⟩,
    /- make all assumptions always accessible. -/
    ⟨`tactic.hygienic, false⟩]
  /- Used when calling `lake build`. -/
  moreLeanArgs := #[
    "-Dtrace.debug=false"]
  /- Used when opening a file in VSCode or when playing the game. -/
  moreServerOptions := #[
    ⟨`trace.debug, true⟩]

/-! Non-Lean build inputs. `MakeGame` copies `images/` into `.lake/gamedata/images/`, so a
changed image must rebuild `Game.lean`. The upstream skeleton hashes the directory with a
custom `inputDir` target; in Lake 5.0.0 such file-input jobs (`inputDir`, `inputTextFile`)
produced a different trace on the build right after a clean build and on the next one, so
`lake build --no-build` refused to replay. The asset input is therefore an ordinary Lean
module, `Game/Assets.lean`, generated from the sorted content manifest
`images/MANIFEST.sha256` by `scripts/assets-manifest.sh` and imported by `Game.lean`. -/

/-- Note: changes to any target in `needs` cause the entire game to be rebuilt. -/
@[default_target]
lean_lib Game where
  needs := #[
    /- The library `GameServer` is not imported by the game, but needed to run it. -/
    `@GameServer/GameServer] -- built the GameServer library, too

@[test_driver]
lean_lib test where
  globs := #[.submodules `Test]
