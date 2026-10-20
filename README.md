# Verified I/O Bounds for External-Memory Connectivity in Lean

MIT 6.506 (Fall 2026) final project by Sigal Minsky-Primus: Abello, Buchsbaum and Westbrook's external-memory connected-components algorithm in Lean 4, with a machine-checked I/O bound. See `docs/proposal.md`.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`) and Mathlib version (`lakefile.toml`) are pinned.

```sh
lake exe cache get   # download prebuilt Mathlib (after cloning or changing Mathlib version)
lake build
```
