# syntax=docker/dockerfile:1.7
# The prime atlas — pinned engine + game image. See docker/versions.lock for the resolved
# tuple and README.md for the stages. Never builds Mathlib from source: the `deps` stage
# fails if the prebuilt cache is incomplete.
ARG NODE_IMAGE=mcr.microsoft.com/devcontainers/javascript-node:26-bookworm@sha256:008d90daa542ed4e8c53a0233eb482d028d050700d01a4f4206a8efc89466b39

# ---------------------------------------------------------------------------------------
# engine: lean4game host (Node) + its Lean subtree at the pinned commit, elan + toolchain
# ---------------------------------------------------------------------------------------
FROM ${NODE_IMAGE} AS engine
ARG LEANGAME_SHA=8e19f0f298cf34654a5c7d68482987b44296e010
ARG LEANGAME_TAG=v4.36.0
ARG ELAN_VERSION=v4.5.0
ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.36.0
SHELL ["/bin/bash", "-o", "pipefail", "-c"]

# Fetch the engine by commit SHA (fail closed), cross-check the release tag and toolchain.
RUN mkdir -p /workspaces/leangame && cd /workspaces/leangame \
 && git init -q \
 && git remote add origin https://github.com/leanprover-community/lean4game.git \
 && git fetch -q --depth 1 origin "$LEANGAME_SHA" \
 && git checkout -q FETCH_HEAD \
 && git fetch -q --depth 1 origin "refs/tags/${LEANGAME_TAG}:refs/tags/${LEANGAME_TAG}" \
 && test "$(git rev-parse "refs/tags/${LEANGAME_TAG}^{commit}")" = "$LEANGAME_SHA" \
 && test "$(cat server/lean/lean-toolchain)" = "$LEAN_TOOLCHAIN" \
 && test "$(cat GameSkeleton/lean-toolchain)" = "$LEAN_TOOLCHAIN" \
 && chown -R node:node /workspaces


USER node
# Host dependencies from the pinned lockfile; no Cypress binary.
RUN cd /workspaces/leangame && CYPRESS_INSTALL_BINARY=0 npm ci && npm cache clean --force

# User-space elan (pinned release) and the pinned toolchain only.
RUN curl -sSfL "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-x86_64-unknown-linux-gnu.tar.gz" -o /tmp/elan.tar.gz \
 && mkdir -p /tmp/elan && tar -xzf /tmp/elan.tar.gz -C /tmp/elan \
 && /tmp/elan/elan-init -y --no-modify-path --default-toolchain "$LEAN_TOOLCHAIN" \
 && rm -rf /tmp/elan /tmp/elan.tar.gz
ENV PATH="/home/node/.elan/bin:${PATH}"
RUN lean --version && lake --version && elan --version

# ---------------------------------------------------------------------------------------
# deps: the game's locked dependency set + the prebuilt Mathlib cache (fail closed)
# ---------------------------------------------------------------------------------------
FROM engine AS deps
ARG CPUSET=6-19
ARG JOBS=4
ENV NTGAME_CPUSET=${CPUSET} NTGAME_JOBS=${JOBS}
WORKDIR /workspaces/lean-number-theory-game
# The Mathlib download layer depends only on the pins and the fetch script, so that edits to
# the other build scripts do not repeat the multi-GB download.
COPY --chown=node:node scripts/in-image/fetch-cache.sh /workspaces/scripts/fetch-cache.sh
COPY --chown=node:node lean-toolchain lakefile.lean lake-manifest.json ./
RUN cp lake-manifest.json /workspaces/manifest.orig && /workspaces/scripts/fetch-cache.sh
COPY --chown=node:node scripts/in-image/ /workspaces/scripts/
RUN /workspaces/scripts/verify-cache.sh
# Narrow, audited engine patches (see engine-patches/README.md): applied after the Mathlib cache
# layers so that a patch change never refetches the cache, and before the GameServer build.
COPY --chown=node:node engine-patches/ /workspaces/engine-patches/
RUN cd /workspaces/leangame && /workspaces/engine-patches/apply.sh /workspaces/leangame
RUN /workspaces/scripts/build-gameserver.sh

# ---------------------------------------------------------------------------------------
# game: the game itself, kernel-checked, with `.lake/gamedata` emitted by `MakeGame`
# ---------------------------------------------------------------------------------------
FROM deps AS game
COPY --chown=node:node . .
RUN /workspaces/scripts/build-game.sh

# ---------------------------------------------------------------------------------------
# play: what ./play.sh runs
# ---------------------------------------------------------------------------------------
FROM game AS play
COPY --chown=node:node docker/entrypoint.sh /workspaces/entrypoint.sh
ENV HOST=127.0.0.1 PORT=8000 CLIENT_PORT=3000 \
    NODE_OPTIONS=--dns-result-order=ipv4first \
    LEAN_IDLE_MINUTES=60
EXPOSE 3000
WORKDIR /workspaces/leangame
ENTRYPOINT ["/workspaces/entrypoint.sh"]
