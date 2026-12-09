# Third-party notices

| Component | Where | License | Notes |
|---|---|---|---|
| lean4game (`leanprover-community/lean4game` `v4.36.0`, `8e19f0f2`) | built into the Docker image at `/workspaces/leangame`; Lean subtree `server/lean` is the `GameServer` package this game depends on | GPL-3.0 (see upstream `LICENSE`; `licenses/` for the Apache-2.0 parts copied from Lean, Batteries and Mathlib) | Not vendored into this repository. Patches under `engine-patches/` are published diffs against that commit and keep the upstream notices (GPL-3.0). |
| GameSkeleton (`hhu-adam/GameSkeleton`, the `GameSkeleton/` folder of the same commit) | `lakefile.lean` and the file layout under `Game/` follow it | MIT (Copyright 2023 Jon Eugster) | |
| Lean 4 `v4.36.0` and Lake | toolchain inside the image (user-space elan) | Apache-2.0 | |
| Mathlib `v4.36.0` (`fc4f59e5`) and its dependencies (Batteries, Aesop, Qq, ProofWidgets, importGraph, LeanSearchClient, Plausible), `lean-i18n`, `lean4-cli` | `.lake/packages` inside the image, prebuilt cache via `lake exe cache get` | Apache-2.0 | |
| `mcr.microsoft.com/devcontainers/javascript-node:26-bookworm` | base image (digest in `docker/versions.lock`) | MIT (devcontainers images), Debian and Node.js licenses | |
| Playwright (`@playwright/test` 1.65.2, `mcr.microsoft.com/playwright`) | `tests/browser/` only | Apache-2.0 | test tooling, not part of the game |

The mathematics follows David A. Cox, *Primes of the form x² + ny²*, chapter 1, and the
classical Thue/Gauss arguments; no text or artwork is copied from any book or game. All
diagrams under `images/` are original.
