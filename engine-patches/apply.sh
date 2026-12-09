#!/usr/bin/env bash
# Applies the audited engine patches (engine-patches/*.patch, in name order) to the pinned
# lean4game checkout given as $1, and records the combined hash of the applied diff in
# engine-patches/applied.sha256 inside the checkout. With no patches it records "none".
set -euo pipefail
dir="${1:?engine checkout}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$dir"
shopt -s nullglob
patches=("$here"/*.patch)
if [ "${#patches[@]}" -eq 0 ]; then
  echo "none" > engine-patches.sha256
  echo "engine-patches: none"
  exit 0
fi
for p in "${patches[@]}"; do
  echo "engine-patches: applying $(basename "$p")"
  git apply --check "$p"
  git apply "$p"
done
git diff | sha256sum | cut -d' ' -f1 > engine-patches.sha256
echo "engine-patches: applied $(cat engine-patches.sha256)"
