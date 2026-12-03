# mplus-chain-lean

Author: Heywood Geblomi. Public snapshot built 24 November 2026.

## What this is

A small Lean 4 (v4.35.0) package. `MplusChain.lean` is a pure computation that links the stored matrices `M_plus` and `A` (from `data/kz_along_A.json` in [HeywoodGeblomi/omega-ed6-h1plus-measure](https://github.com/HeywoodGeblomi/omega-ed6-h1plus-measure) at commit `b7c4a7a`) to a stored 2:1 log-eigenvalue ratio. Numbers of the form a + b√3 are kept as integer pairs (a, b). No Mathlib.

The file proves, in the integer-pair encoding of a + b√3, three eigenvector equations for the hardcoded 2×2 matrices `P`, `Q`, and `A` (`P_eig`, `Q_eig`, `A_eig`): `P` has eigenvalue -(2+√3)^2 for the displayed vector ((1, 0), (-4, 2)), `Q` has eigenvalue -(2+√3) for ((3, 0), (3, 1)), and `A` has eigenvalue (2+√3)^3 for ((10, 0), (-5, 15)). It does not prove that these are the only eigenvalues; uniqueness and spectral radius are not proved by `P_eig`, `Q_eig`, or `A_eig`.

As stored, the 4×4 `M_plus` has 2×2 blocks with traces -14 and -4 and an exact 2:1 ratio of log eigenvalues (log|λ|); that 2:1 is a log-eigenvalue ratio, not a trace ratio (-14/-4 is 3.5). Under the physical-signs assumption (vertical twists flipped, k -> -k; see `PhysicalSigns.lean`), the 2×2 derivative-twist blocks [[1,8],[2,17]] (trace 18) and [[7,2],[3,1]] (trace 8) have a log-eigenvalue ratio of about 1.40 (1.399), not a trace ratio. A is not a sub-action of M_plus.

The file does not prove that these are the only eigenvalues, that `M_plus` is the real H1+ action of the affine map with derivative `A`, or anything about the global Masur-Veech exponents.

## PhysicalSigns.lean (assumption-based)

`PhysicalSigns.lean` is a separate file; `MplusChain.lean` is unchanged. It has two clearly separated parts, plus a numeric bracket.

- **As stored.** The word `w = [(1,3),(2,4),(2,4),(3,2),(0,2)]`, with every letter twisting the same direction, rebuilds the stored `M_plus` and `A` (`stored_word_gives_Mplus`, `stored_deriv_gives_A`). The blocks are the `P` and `Q` of `MplusChain.lean` (`stored_block02_is_P`, `stored_block13_is_Q`), with traces -14 and -4 (`stored_block_traces_dets`). The exact 2:1 log-eigenvalue ratio lives here.
- **Assumption: physical signs.** `physicalConv` flips k to -k for vertical letters (core index 2 or 3). This is a modeling assumption, not recovered from repo data, and it is a definition choice, not an `axiom`. Under it, `w` gives `M_phys` (`phys_word_gives_Mphys`) with blocks of trace 18 and 8 and determinant 1 (`phys_block_traces_dets`), the same `A` (`phys_deriv_same_A`), and both eigenvalues of each block as eigenvector equations: 9 ± 4√5 and 4 ± √15 (`phys_B0_eig_plus`, `phys_B0_eig_minus`, `phys_B1_eig_plus`, `phys_B1_eig_minus`). The derivative blocks of the toy model are `deriv_block_c0` and `deriv_block_c1`.
- **Ratio bracket, integers only.** `ratio_1399_1400_certificate` states integer inequalities: squaring certificates for rational bounds on 9 + √80 and 4 + √15, and the power inequalities lam8^1399 < lam18^1000 < lam8^1400 in cleared-denominator form (`pow_lower_cert`, `pow_upper_cert`). They are equivalent to 1.399 < log(lam18)/log(lam8) < 1.400 only through the informal step that log is monotone. Real numbers and `log` do not appear in this file, and nothing here shows the physical convention is the right one for a real surface.

## How to check it

You need Lean 4.35.0 (see `lean-toolchain`).

```
lake build
python3 scripts/honesty_checks.py all
```

To verify file hashes against the current pin:

```
sha256sum -c FROZEN_v4.sha256
```

`FROZEN_v1.sha256` is the original frozen snapshot, unchanged from commit `67476f6`. It matches that original tree, not this tree. `FROZEN_v2.sha256` is the post-formalization hash of the same four files. `FROZEN_v3.sha256` adds the honesty check script and workflow. `FROZEN_v4.sha256` is the current pin: the v3 files plus `PhysicalSigns.lean`, with the updated `Axioms.lean`, `lakefile.toml` and `scripts/honesty_checks.py`. None of the pins cover `README.md`.

## Status

The Lean file is a computation on stored matrices, not a geometric theorem. `FROZEN_v1.sha256` is the original frozen snapshot, unchanged. `FROZEN_v2.sha256` is the post-formalization hash of the same files. `FROZEN_v4.sha256` is the current pin.

No files were skipped from the source tree.
