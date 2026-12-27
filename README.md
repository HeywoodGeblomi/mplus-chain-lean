# mplus-chain-lean

Author: Heywood Geblomi. Public snapshot built 24 November 2026.

## Prose-to-Lean claim table

See the [prose-to-Lean claim table](CLAIMS.md) for the exact module and declaration
behind each claim, a complete inventory of named declarations, and the statements
that are **not proved in Lean**. It controls wherever this README or a Lean
comment uses broader informal wording. In particular, geometric, physical and
literature interpretations, real logarithms and spectral radii are not formalized.
The frozen v1 files are retained byte for byte, including their original comments.

Run all build and honesty checks with:

```
python3 scripts/honesty.py all
```

## What this is

A small Lean 4 (v4.35.0) package. `MplusChain.lean` is a pure computation on hardcoded matrices transcribed from the stored matrices `M_plus` and `A` (from `data/kz_along_A.json` in [HeywoodGeblomi/omega-ed6-h1plus-measure](https://github.com/HeywoodGeblomi/omega-ed6-h1plus-measure) at commit `b7c4a7a`). Lean does not read that data or prove the correspondence. Numbers of the form a + b√3 are kept as integer pairs (a, b). No Mathlib.

The file proves three eigenvector equations in this encoding: the hardcoded matrix `P` has eigenvalue encoded as -(2+√3)^2 (`P_eig`), `Q` has eigenvalue encoded as -(2+√3) (`Q_eig`), and `A` has eigenvalue encoded as (2+√3)^3 (`A_eig`). Interpreting these as blocks of `M_plus`, and interpreting the exponents as log-rates 2, 1, and 3 times log(2+√3), a ratio of exactly 2:1, and 2/3 and 1/3 of log ρ(A), is informal and is not proved in Lean.

The exact 2:1 in this package depends on the toy model's sign choice. With physical signs the logarithmic ratio is reported to be about 1.40. A is not a sub-action of M_plus. These three statements are informal and are not proved in Lean.

The file does not prove that these are the only eigenvalues, that `M_plus` is the real H1+ action of the affine map with derivative `A`, or anything about the global Masur-Veech exponents.

## How to check it

You need Lean 4.35.0 (see `lean-toolchain`).

```
lake build
```

Or check the frozen hash file:

```
sha256sum -c FROZEN_v1.sha256
```

## Status

The Lean file is a computation on stored matrices, not a geometric theorem. The hash file is the original frozen hash, unchanged.

The original snapshot was reported to include every file from its source tree; this is historical provenance, not a Lean-checked statement.

## v2: spectrum over Z[√3] and the X(2,0) multi-twist no-go

New modules, added without touching any file pinned by `FROZEN_v1.sha256`
(`MplusChain.lean`, `Axioms.lean`, `lakefile.toml`, `lean-toolchain`). Because
`lakefile.toml` is pinned, the new modules are not registered as lake libraries;
they are compiled directly (see `.github/workflows/ci.yml`).

### `MplusSpectrum.lean`

Imports the frozen `MplusChain.lean`. Over Z[√3] (integer pairs, as in v1) it proves:

- ring laws for Z[√3]; the norm `N(a + b√3) = a² - 3b²`, its multiplicativity,
  `N(u) = 1`, `u · conj u = 1`; and that Z[√3] has no zero divisors, from
  `a² = 3b² → a = b = 0` by 3-adic descent on `Nat`;
- `det P = det Q = det A = 1`;
- `charPoly P λ = λ² + 14λ + 1 = (λ + u²)(λ + u⁻²)`,
  `charPoly Q λ = λ² + 4λ + 1 = (λ + u)(λ + u⁻¹)`,
  `charPoly A λ = λ² - 52λ + 1 = (λ - u³)(λ - u⁻³)`;
- eigenvalue uniqueness: any `λ` in Z[√3] that has a nonzero eigenvector is one of
  those two roots (`P_eigen_unique`, `Q_eigen_unique`, `A_eigen_unique`);
- dominance in the Z[√3] order: `|λ_max| > 1 > |λ_min|` for each matrix, and the
  exact power identities `|λ_max P| = |λ_max Q|²` and `|λ_max A| = |λ_max Q|³`
  (no real logarithm is used).

These are still the stored toy-sign matrices of v1. The exact 2:1 remains a
toy-sign artifact. No physical-sign matrix is formalized here: no stored file in
`omega-ed6-h1plus-measure` contains one.

### `X20SymplecticNoGo.lean`

The stored rational matrices interpreted as multi-twists of the `D = 8` Prym surface `X(2,0)`
(`ΩE_8(6)`, Lanneau–Nguyen, arXiv:2210.13503, Fig. 4.6), as stored in
`omega-ed6-h1plus-measure/data/x20_exact_affine.json`:

```
T_H = [[1,0,0,0],[0,1,0,0],[2,0,1,0],[0,1,0,1]]
T_V = [[1,0,1/2,0],[0,1,0,1],[0,0,1,0],[0,0,0,1]]
```

together with their inverses, over core Lean `Rat`. It proves:

- all four generators are symplectic for `J` (the form that pairs coordinates
  `(0,2)` and `(1,3)`), and every word in the four letters evaluates to a
  symplectic matrix (`evalWord_symp`);
- every word is block-diagonal on `(0,2)` and `(1,3)`, and both blocks have
  determinant 1 (`evalWord_blockDiag`, `det_blocks_one`);
- all-words conjugacy: `D = diag(2, 1)` in `GL(2, Q)` satisfies
  `D · B1(w) · D⁻¹ = B2(w)` for every word `w` (`all_words_conj`);
- hence for every word the blocks have equal trace, equal determinant, equal
  characteristic polynomial, and the same rational roots of it; and for the
  max-entry norm, `‖B1 w‖ / 2 ≤ ‖B2 w‖ ≤ 2 ‖B1 w‖`, also for every power
  `B1(w)^n`, `B2(w)^n` (`norm_sandwich`, `norm_sandwich_pow`).

Reading (informal, not formalized): the two `H_1^+` blocks grow at the same rate
along every word, periodic orbit, or random walk in `⟨T_H, T_V⟩`, so the ratio is
`1 : 1` there. Limits and logarithms are not formalized. Nothing is claimed about
generators outside `⟨T_H, T_V⟩` or about the Masur–Veech average.

Tier 3 is not included. In `x20_exact_affine.json` the silver unit blocks are
marked "field-compatible candidates, not yet proved to be φ_* for an affine
diffeomorphism of the polygon", and the butterfly lifts in
`x20_certified_butterfly.json` are described as part of an incomplete generating
set. No third geometric generator is formalized.

### `AxiomsV2.lean`

`#print axioms` audit for the v2 theorems. Each depends only on `propext`,
`Classical.choice`, `Quot.sound`, or on no axioms.

### Checking v2

```
sha256sum -c FROZEN_v1.sha256
lake build
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/MplusSpectrum.olean MplusSpectrum.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/X20SymplecticNoGo.olean X20SymplecticNoGo.lean
lake env lean -DwarningAsError=true AxiomsV2.lean
python3 check_nosorry.py MplusChain.lean Axioms.lean MplusSpectrum.lean X20SymplecticNoGo.lean AxiomsV2.lean
```

## v3: exact X(2,0) polygon homology and symmetry breaking

Adds two new modules (still keeping all four files in `FROZEN_v1.sha256` unchanged) that replace the decoupled `data/x20_exact_affine.json` model of v2 with the exact glued polygon of the Lanneau–Nguyen Model B `D = 8` Prym eigenform `X_8(2, 1, 0, 0) ∈ ΩE_8(6) ⊂ H(6)` (arXiv:1802.04879 Prop. 2.2 / Fig. 2 right; arXiv:2210.13503 §4.4).

### `X20PolygonHomology.lean`

Defines algebraic data interpreted as the 8-dimensional CW homology `H_1(X_8(2, 1, 0, 0), Z)` (single cone point of angle `14π`, genus `g = 4`, 11 edges, 4 rectangular faces in `Q(√2)²`). The geometric and topological identification is not formalized. Lean proves:

- the exact ribbon-graph intersection matrix `Ω_8` is skew-symmetric and unimodular (`Ω_8 · Ω_8⁻¹ = I_8`);
- the Prym involution `τ_*` satisfies `τ_*² = I_8`, preserves `Ω_8`, and negates every `Q(√2)` holonomy period (`τ^* ω = -ω`);
- on the 4D `+1`-eigenspace `H_1^+` Darboux basis `(γL, γS, δL, δS)`, `Ω_8` restricts to `2 · X20.J`;
- the general algebraic multi-twist operator `dehnMultiTwist` preserves `⟨·, ·⟩` when its core vectors have pairwise zero intersection, and a `τ`-paired twist of the form stated in `dehnPair_comm_tau` commutes with `τ_*`;
- instantiated on the exact horizontal and vertical cylinder decompositions of `X_8(2, 1, 0, 0)`, both multi-twists satisfy exact `Q(√2)` holonomy equivariance for all `v ∈ H_1`:
  `hol(TH_op v) = [[1, 2], [0, 1]] · hol(v)` and `hol(TV_op v) = [[1, 0], [-(3+2√2), 1]] · hol(v)`;
- on the `H_1^+` Darboux basis, `TH_geom = [[1,0,1,0],[0,1,0,2],[0,0,1,0],[0,0,0,1]]` is block-diagonal, while `TV_geom = [[1,0,0,0],[0,1,0,0],[-2,-2,1,0],[-2,-3,0,1]]` couples the long and short blocks (both proved in `Sp(4, Q)` for `X20.J`).

### `X20SymmetryBreak.lean`

Proves that the stored vertical multi-twist matrix `TV_geom` breaks the block-diagonal conjugacy of v2. Its interpretation as a pseudo-Anosov map on `H_1^+` is informal:

- `TV_geom` is not block-diagonal (`TV_geom_not_blockDiag`) and breaks the `diag(2, 1)` conjugacy (`TV_geom_breaks_conjD`);
- `M_geom = TH_geom · TV_geom⁻¹ ∈ Sp(4, Q)` (with hyperbolic `SL(2, Z[√2])` derivative `D_M = [[7+4√2, 2], [3+2√2, 1]]`) has exact reciprocal characteristic polynomial `pM(λ) = λ⁴ - 12λ³ + 26λ² - 12λ + 1` and satisfies Cayley–Hamilton;
- exact trace-quadratic reduction `pM(λ) = λ² · qM(λ + λ⁻¹)` where `qM(s) = s² - 12s + 24` has exact `Q(√3)` roots `s_1 = 6 + 2√3`, `s_2 = 6 - 2√3` and rational sign-change brackets `2 < 2.53 < s_2 < 2.54 < 9.46 < s_1 < 9.47`;
- direct rational sign changes on `pM(λ)` occur across `(2, 2.05)` and `(9.35, 9.36)`, with certified power bounds `(2.05)³ < 9.35` and `205^31 < 935^10 · 100^21` (informal reading: `λ_1^+ / λ_2^+ > 3.1 > 1`; real numbers and logarithms are not formalized).

## v4: multi-discriminant Model B family and deeper `X_8(2, 1, 0, 0)` Veech spectrum

Adds two further modules (still keeping all four files in `FROZEN_v1.sha256` unchanged):

### `ModelBFamily.lean`

Parametric formalization of the Lanneau–Nguyen Model B (`t = 0`) Prym eigenform family `X_D(w, h, 0, e) ∈ ΩE_D(6) ⊂ H(6)` (`D = e² + 4wh`, `(e + 2h)² < D < (e + 4h)²`), sharing the exact 4-rectangle CW complex, `Ω_8`, `τ_*`, and `H_1^+` Darboux basis of `X20PolygonHomology.lean`. Proves:

- parametric `Q(√D)` holonomy arithmetic and `τ_*`-anti-equivariance for all `(D, w, h, e)`;
- parametric 8D symplectic preservation, `τ_*`-equivariance, `H_1^+` restriction to `Sp(4, Q)`, and closed-form reciprocal characteristic polynomial for `M_param = TH_param · TV_param⁻¹`;
- exact `Q(√D)` holonomy equivariance on all 8 basis edges for four verified non-square discriminants:
  - `D = 5`  `(w=1, h=1, e=-1)`: `M_5`  has `p(λ) = λ⁴ - 7λ³ + 13λ² - 7λ + 1`,  `λ₂ ∈ (1.83, 1.84)`, `λ₁ ∈ (4.39, 4.40)`,  certified ratio `∈ (2, 5/2)`;
  - `D = 8`  `(w=2, h=1, e=0)`:  `M_8`  has `p(λ) = λ⁴ - 12λ³ + 26λ² - 12λ + 1`, `λ₂ ∈ (2.04, 2.05)`, `λ₁ ∈ (9.35, 9.36)`,  certified ratio `∈ (3, 16/5)`;
  - `D = 12` `(w=3, h=1, e=0)`:  `M_12` has `p(λ) = λ⁴ - 14λ³ + 32λ² - 14λ + 1`, `λ₂ ∈ (2.18, 2.19)`, `λ₁ ∈ (11.27, 11.28)`, certified ratio `∈ (3, 16/5)`;
  - `D = 17` `(w=4, h=1, e=1)`:  `M_17` has `p(λ) = λ⁴ - 13λ³ + 28λ² - 13λ + 1`, `λ₂ ∈ (1.95, 1.96)`, `λ₁ ∈ (10.43, 10.44)`, certified ratio `∈ (17/5, 4)`;
- interval certificates `no_universal_two_to_one` (for the four cases `D = 5, 8, 12, 17` only) and cross-discriminant separation `modelB_ratio_varies_across_discriminants`. In this section and the next, eigenvalue intervals and logarithmic ratios are informal readings of rational sign changes and integer inequalities.

### `X8VeechSpectrum.lean`

Defines two further diagonal parabolic multi-twist operators on the stored data interpreted as `X_8(2, 1, 0, 0)`:

- `T_diag` (slope `1/√2`, multiplicities `(1,1,1,1)`): exact `SL(2, Q(√2))` parabolic derivative `D_diag = [[-6-5√2, 10+7√2], [-5-(7/2)√2, 8+5√2]]` (`det = 1`, `tr = 2`, fixes `(√2, 1)`) and `Sp(4, Q)` matrix on `H_1^+`;
- `T_one` (slope `1`, multiplicities `(1,1,1,1)`): exact `SL(2, Q(√2))` parabolic derivative `D_one = [[-9-7√2, 10+7√2], [-10-7√2, 11+7√2]]` (`det = 1`, `tr = 2`, fixes `(1, 1)`) and `Sp(4, Q)` matrix on `H_1^+`.

Certifies a 5-geodesic dilatation spectrum table in `⟨TH_geom, TV_geom, T_diag⟩ ⊂ Sp(4, Q)` on the same surface `X_8(2, 1, 0, 0)`:

| Word | Reciprocal quartic | `λ₂` bracket | `λ₁` bracket | Certified `λ₁⁺/λ₂⁺` bracket |
|---|---|---|---|---|
| `W1 = TH⁴ · T_diag⁻¹` | `λ⁴ - 20λ³ + 70λ² - 20λ + 1` | `(4.09, 4.10)` | `(15.59, 15.60)` | `(19/10, 2)` (**`< 2`**) |
| `W2 = TH · T_diag⁻¹` | `λ⁴ - 8λ³ + 16λ² - 8λ + 1` | `(2.11, 2.12)` | `(5.22, 5.23)` | `(2, 5/2)` |
| `W3 = TH³ · TV⁻¹` | `λ⁴ - 28λ³ + 90λ² - 28λ + 1` | `(3.30, 3.31)` | `(24.35, 24.36)` | `(5/2, 3)` |
| `W4 = TH · TV⁻¹` | `λ⁴ - 12λ³ + 26λ² - 12λ + 1` | `(2.04, 2.05)` | `(9.35, 9.36)` | `(3, 4)` |
| `W5 = TV · T_diag⁻¹` | `λ⁴ - 16λ³ + 32λ² - 16λ + 1` | `(1.50, 1.51)` | `(13.75, 13.76)` | `(6, 7)` (**`> 6`**) |

Proves `x8_strict_ratio_variation` (combined numerical certificates for the five separated intervals) and `x8_two_to_one_fails_both_sides` (interval incompatibility for W1, W2 and W5; W3 and W4 are covered by their separate ratio certificates). Identifying these matrices with closed geodesics is informal.

### `PingPongMinDilatation.lean`

Abstract zero-Mathlib ordered-field formalization of the **Universal Ping-Pong & Minimal-Trace Theorem** for any 2-parabolic subgroup `⟨U_a, L_b⟩ ⊂ SL(2, F)` with `U_a = [[1, a], [0, 1]]`, `L_b = [[1, 0], [-b, 1]]`, `a > 0`, `b > 0`:

- Self-contained ordered field (`OrdField`) and ordered quadratic extension (`QuadExt F Δ`, `exists_sqrt_extension`) library over core Lean 4;
- **Ping-Pong Free Group Theorem (`ping_pong_free_rank2`):** for `ab ≥ 4`, every non-empty reduced word in `U_a^{±1}, L_b^{±1}` evaluates to a matrix `≠ ±I`; the conclusion that `⟨U_a, L_b⟩` is free of rank 2 is the informal group-theoretic reading;
- **Universal Minimal-Trace Theorem (`universal_min_trace_ge`, `universal_min_trace_iff`, `universal_min_trace_LU_ge`, `universal_min_trace_LU_iff`):** for `ab > 4` and EVERY cyclically reduced alternating word `w` (`ValidAlt w`), `|tr(W)| ≥ ab - 2`, with equality **if and only if** `w = [(1, 1)]` or `[(-1, -1)]` (i.e. `U_a · L_b`, `U_a⁻¹ · L_b⁻¹`, `L_b · U_a`, `L_b⁻¹ · U_a⁻¹`);
- **Dilatation Monotonicity (`dilatation_strict_mono`, `dilatation_mono_le`):** for hyperbolic `λ > 1` with `λ + 1/λ = t`, `t₁ < t₂ ↔ λ₁ < λ₂`.

### `ModelBMinDilatation.lean`

Specializes `PingPongMinDilatation.lean` universally across the **entire infinite family** of valid integer Lanneau–Nguyen Model B (`t = 0`) Prym eigenform prototypes `P = (w, h, e)` (`w > 0, h > 0, p = w - e - h > 0, q = 2e + 4h - w > 0`, `D = e² + 4wh`, proved equivalent to integer solutions of `ModelBFamily.ValidModelB`):

- **Universal `Q(√D)` holonomy equivariance (`TH_modelB_hol_equiv`, `TV_modelB_hol_equiv`):** proves `hol(T_H v) = D_H · hol(v)` and `hol(T_V v) = D_V · hol(v)` for EVERY valid prototype `P : ModelBProto` and EVERY `v ∈ H_1(X, Q)`;
- **Universal shear-product lower bound (`modelB_shear_pos_and_gt_four`, `modelB_ping_pong_free_rank2`):** states `a > 0`, `b > 0`, and `ab > 4` for EVERY prototype `P`, and that every nonempty reduced word evaluates to a matrix `≠ ±I`. The intermediate bound `ab ≥ 13/2` is used inside the proof but is not a separate exported conclusion;
- **Exact Global Minimum across all prototypes & all words (`modelB_minimal_exact_trace`, `modelB_global_min_trace_nonminimal`, `modelB_global_min_dilatation_minimal`, `modelB_global_min_dilatation_nonminimal`):**
  - Attained uniquely (up to positive integer scaling `(d, d, -d)`) at the `D = 5` prototype `(w, h, e) = (1, 1, -1)` (`protoD5`) by the shortest alternating word `D_H · D_V` (and inverse/cyclic shift):
    - Exact minimal hyperbolic trace: `t_min = ab - 2 = (3 + 3√5)/2 = 3φ ≈ 4.854102`, satisfying `t_min² - 3t_min - 9 = 0` (`4854/1000 < t_min < 4855/1000`);
    - Exact minimal reciprocal quartic: `P_min(λ) = λ⁴ - 3λ³ - 7λ² - 3λ + 1 = λ²((λ + 1/λ)² - 3(λ + 1/λ) - 9)` (`minDilatationPoly_reduction`);
    - Certified rational bracket: `λ_min ∈ (46385/10000, 46386/10000)` (`minDilatation_exact_and_bracket`);
  - Every non-minimal prototype `¬ P.isMinimal` satisfies `ab ≥ 15/2`, hence `|tr(W)| ≥ 11/2 > t_min` and `λ(W) > 531/100 > 46386/10000 > λ_min` for EVERY valid alternating word `W`.
