#!/usr/bin/env bash
# Generate and run the axiom audit for the tree in the current directory (a built game tree):
# every `Statement` of every world imported by Game.lean, plus every theorem of the Lib/Rewards
# modules that are built. Prints one `AXIOMS <name>: [...]` line per declaration.
set -euo pipefail
GAME="${1:-.}"; cd "$GAME"
mapfile -t worlds < <(grep -oE '^import Game\.Levels\.[A-Za-z0-9_]+' Game.lean | sed 's/^import Game.Levels.//')
stmts=(); imports=()
for w in "${worlds[@]}"; do
  imports+=("Game.Levels.$w")
  while IFS= read -r n; do stmts+=("NTGame.$n"); done < <(grep -hoE '^Statement [A-Za-z0-9_]+' Game/Levels/"$w"/L*.lean | awk '{print $2}')
done
helpers=()
for f in Game/Lib/*.lean Game/Rewards/*.lean; do
  [ -f "$f" ] || continue
  m="${f%.lean}"; [ -f ".lake/build/lib/lean/$m.olean" ] || { echo "# not built, skipped: $m" >&2; continue; }
  imports+=("${m//\//.}")
  while IFS= read -r n; do helpers+=("NTGame.$n"); done < <(grep -hoE "^theorem [A-Za-z0-9_']+" "$f" | awk '{print $2}')
done
{
  for m in "${imports[@]}"; do echo "import $m"; done
  echo; echo "open Lean in"; echo "run_cmd do"; echo "  let env ← getEnv"; echo "  let names : List Name := ["
  for n in "${stmts[@]}" "${helpers[@]}"; do echo "    \`$n,"; done
  echo "    ]"
  echo "  for n in names do"
  echo "    let some _ := env.find? n | throwError s!\"MISSING {n}\""
  echo "    let axs ← collectAxioms n"
  echo "    logInfo m!\"AXIOMS {n}: {axs.toList}\""
} > /tmp/Axioms.lean
echo "# statements ${#stmts[@]} helpers ${#helpers[@]} worlds ${worlds[*]}"
nice -n 19 lake env lean /tmp/Axioms.lean
