#!/usr/bin/env bash
# Starts the lean4game host in dev mode (the only mode that serves local games) with the
# Node API on 127.0.0.1:8000 inside the container and Vite on 0.0.0.0:3000, which
# ./play.sh publishes to the host's 127.0.0.1:3000 only. Lean checks run niced.
set -euo pipefail
cd /workspaces/leangame
export HOST="${HOST:-127.0.0.1}" PORT="${PORT:-8000}" CLIENT_PORT="${CLIENT_PORT:-3000}"
# Lean instances spawned by the host inherit this niceness.
exec nice -n "${NTGAME_NICE:-19}" npm start
