# An Upper Bound for the Complex Grothendieck Constant (`C_10b <= 1.4048966`)

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) that for every $m, n \in \mathbb{N}$, every complex matrix $A \in \mathbb{C}^{m \times n}$ whose complex polydisk bilinear norm is at most $M$, and every family of vectors $u_1, \dots, u_m, v_1, \dots, v_n$ of norm $\le 1$ in any complex inner product space $H$ (not required to be complete),

$$\left\|\sum_{i=1}^m \sum_{j=1}^n A_{ij} \langle u_i, v_j \rangle\right\| \le \frac{7024483}{5000000} M.$$

See `Solution.lean` (`ComplexGrothendieckUB.complex_grothendieck_upper_bound`) for the main theorem.

## Background and Prior Bounds

Constant `10b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/10b.html) is the smallest constant $C$ satisfying the complex Grothendieck inequality over finite complex matrices and complex Hilbert spaces with unit-circle scalars and unit-sphere vectors. The closed-polydisk scalar hypothesis is equivalent to the unit-circle formulation by coordinate-wise affinity / maximum modulus (not separately formalized; see `formalization.yaml` `fidelity`), while closed-unit-ball vector families are padded to unit vectors inside `GrothendieckCore.lean`.

Selected prior bounds and related work (as of 2026-12-21; `*` follows the catalog convention for limited independent verification):

- **G. Pisier (1978)** (`[P1978]`, [doi:10.1016/0022-1236(78)90038-1](https://doi.org/10.1016/0022-1236(78)90038-1)): $K_G^{\mathbb{C}} \le e^{1 - \gamma} \approx 1.5262051$.
- **U. Haagerup (1987)** (`[H1987]`, [doi:10.1007/bf02790792](https://doi.org/10.1007/bf02790792)): $K_G^{\mathbb{C}} \le \frac{8}{\pi(K_0 + 1)} \approx 1.4049091327358$, where $K_0 \approx 0.812558$ is the unique root in $(0, 1)$ of Haagerup's defining integral equation.
- **S. Heilman, C. Jones, and G. Malavolta (2026)** (`[HJN26]`, [arXiv:2609.25462](https://arxiv.org/abs/2609.25462)): catalog Theorem 1.1 bounds $1.4^* < K_G^{\mathbb{C}} < 1.404898554746^*$ (paper body Eq. (6.36): $1.404898554745441$).
- **Catalog entry `[Iqb2026x]` (2026)**: $K_G^{\mathbb{C}} \le 1.40489689^*$.
- **A. Uyar (2026)** ([`aliuyar1234/verified-math-bounds@446dcfe6`](https://github.com/aliuyar1234/verified-math-bounds/tree/446dcfe64dc98fa6cf2015844a116bbc12b0162e/142-complex-grothendieck), dated 2026-12-05, not independently checked here): reports smaller upper bounds of $1.404570$ in Lean 4.34.0 and $1.404502384$ via an external exact-arithmetic certificate.
- **S. Guo, E. X. Fang, and J. Lu (2026)** (`[GFL26]`, [arXiv:2609.07000](https://arxiv.org/abs/2609.07000)): lower bound $K_G^{\mathbb{C}} > 1.35584631827168$.

The proof adapts Haagerup's complex Gaussian correlation kernel, Schur-power lifting, and triangle-inequality isolation of the linear term (`haagerup_duality_bound`). It combines 43 polynomial-preprocessed kernels (`RealRho`) and 2 28-term radial kernels evaluated via closed-form Gaussian moments (`ZeroQuad`), with nonnegative weights summing to $999999999980 / 10^{12} \le 1$.

Four baseline `RealRho` preprocessors (`realRhoPq0`, `realRhoPq1`, `realRhoPq2`, `realRhoPq4`, carrying weight $998620051376 / 10^{12} \approx 99.8620\%$ of total weight) reuse the 15 rational polynomial coefficients of `RHO_1`–`RHO_4` from [`sheilman77/grothendieck_cx@7139f4cb`](https://github.com/sheilman77/grothendieck_cx/blob/7139f4cb8d0f30c2eb4c1267c46732a9d5229c3f/audit_sparse6_altgroups.py) (lines 43–65), with `RHO_3` negated so all mixture weights are nonnegative. An additional 41 refinement branches (39 `RealRho` branches and 2 `ZeroQuad` branches) and re-optimized mixture weights are added here (see [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)).

This bound improves on Haagerup (`[H1987]`) by $\approx 1.2533e-05$ and on `[Iqb2026x]` ($1.40489689^*$) by $\approx 2.90e-07$. In `MasterCert.lean`, at dyadic scale $2^{80} = 1208925819614629174706176$, combining the 0th-term lower endpoint (`860508862923139096503540`), the sum of nonzero head upper bounds (`105890885321798068`), and the weighted tail bound (`1589644929712706`) gives `denomLo = 860508755442608844992766`, satisfying

$$7024483 \cdot \texttt{denomLo} - 5000000 \cdot 2^{80} = 25884617433770439889978 > 0,$$

so $2^{80}/\texttt{denomLo} \approx 1.4048965940 < 1.4048966$ (margin $\approx 6.02e-09$).

## Proof Overview

The proof comprises 409 local modules under `ComplexGrothendieckUB/` plus `Solution.lean`, `Challenge.lean`, and `AxiomAudit.lean`:

1. **Core reductions, Schur-power lifting, and kernel coefficient bound (`GrothendieckCore`)**: Reduces vector families in any complex inner product space to finite-dimensional unit vectors via an orthonormal basis and padding that preserves all cross inner products, lifts Schur powers $w|w|^{2k}$ and real polynomial preprocessors, bounds higher-order terms by Schur-power lifting, and isolates the linear term (`haagerup_duality_bound`).
2. **Complex Gaussian correlation series (`GaussianKernels`, `GaussianBridge`, `GaussianUnitary`, `UnitaryReduction`, `KernelExpansions`)**: Derives unitary invariance of the complex Gaussian measure on $\mathbb{C}^d$, the complex Gaussian correlation series, and `realRho_branch_bound`.
3. **Holomorphic Cauchy coefficient estimates (`CauchyTail`, `DiskInterval`, `CauchyEstimate`)**: Bounds Taylor coefficients on disks of radius $R > 1$ via Cauchy's formula (`realRho_cauchy_theorem`).
4. **28-term radial kernels (`ZeroQuadKernels`, `ZeroQuadDeriv`, `ZeroQuadBranch`)**: Evaluates all 16 ordered pairs of the four radial basis types in closed form without numerical quadrature and proves symmetrization (`zeroQuad_branch_bound`) and geometric tail majorants.
5. **Dyadic interval arithmetic with 80 fractional bits (`DyadicCoreInt`, `DyadicCoreRat`, `RatIntervalCert`, `DyadicSeriesCert`, `CertVerifiers`, `MasterMix`)**: Verifies cosine circle covers, Horner enclosures, chord-convexity enclosures on $[0, 24)$ plus analytic tails for $t \ge 24$, and series coefficients across all 45 branches (7834 `RealRho` intervals plus 722 `ZeroQuad` intervals, 8556 total).
6. **Branch certificates and assembly (`RealRhoCert0`–`RealRhoCert42`, `ZeroQuadCert0`–`ZeroQuadCert1`, `MasterCertCheck`, `MasterCert`)**: `MasterCertCheck` verifies the final weighted dyadic mixture inequalities using integer arithmetic, `MasterCert` instantiates `master_mixture_bound` across all 45 branch certificates, `Solution.lean` proves the main theorem, and `AxiomAudit.lean` prints its axiom dependencies.

## Verification, Scope, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0 (`Solution.lean` does not import `Challenge.lean`).

- `Solution.lean` and its proof modules contain no `sorry` or `native_decide`; finite checks use `decide +kernel` and `decide`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Certificate generation**: Weights and dyadic certificates were obtained by offline optimization (search scripts are not included); Lean verifies the supplied certificates and analytic bounds.
- `SHA256SUMS.txt` covers the 418 files in `upper-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

Building `Challenge.lean` emits a warning for its Comparator `sorry` placeholder.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
