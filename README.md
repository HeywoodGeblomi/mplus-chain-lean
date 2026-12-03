# mplus-chain-lean

Author: Heywood Geblomi. Public snapshot built 24 November 2026.

## What this is

A small Lean 4 (v4.35.0) package. `MplusChain.lean` is a pure computation that links the stored matrices `M_plus` and `A` (from `data/kz_along_A.json` in [HeywoodGeblomi/omega-ed6-h1plus-measure](https://github.com/HeywoodGeblomi/omega-ed6-h1plus-measure) at commit `b7c4a7a`) to a stored 2:1 ratio. Numbers of the form a + b√3 are kept as integer pairs (a, b). No Mathlib.

The file proves, in the integer-pair encoding of a + b√3, three eigenvector equations for the hardcoded 2×2 matrices `P`, `Q`, and `A` (`P_eig`, `Q_eig`, `A_eig`): `P` has eigenvalue -(2+√3)^2 for the displayed vector ((1, 0), (-4, 2)), `Q` has eigenvalue -(2+√3) for ((3, 0), (3, 1)), and `A` has eigenvalue (2+√3)^3 for ((10, 0), (-5, 15)). It does not prove that these are the only eigenvalues; uniqueness and spectral radius are not proved by `P_eig`, `Q_eig`, or `A_eig`.

The exact 2:1 in this package depends on the toy model's sign choice. With physical signs the trace ratio is about 1.40. A is not a sub-action of M_plus.

The file does not prove that these are the only eigenvalues, that `M_plus` is the real H1+ action of the affine map with derivative `A`, or anything about the global Masur-Veech exponents.

## How to check it

You need Lean 4.35.0 (see `lean-toolchain`).

```
lake build
```

To verify file hashes:

```
sha256sum -c FROZEN_v2.sha256
```

`FROZEN_v1.sha256` is the original frozen snapshot, unchanged from commit `67476f6`. It matches that original tree, not this post-formalization tree. `FROZEN_v2.sha256` is the post-formalization hash of the same four files.

## Status

The Lean file is a computation on stored matrices, not a geometric theorem. `FROZEN_v1.sha256` is the original frozen snapshot, unchanged. `FROZEN_v2.sha256` is the post-formalization hash of the same files.

No files were skipped from the source tree.
