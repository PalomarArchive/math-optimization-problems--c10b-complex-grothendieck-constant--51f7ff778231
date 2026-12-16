# An Upper Bound for the Complex Grothendieck Constant (`C_10b <= 1.404898`)

We prove in Lean 4 that for every $m, n \in \mathbb{N}$, every complex matrix $A \in \mathbb{C}^{m \times n}$ whose complex polydisk bilinear norm is at most $M$, and every family of vectors $u_1, \dots, u_m, v_1, \dots, v_n$ of norm $\le 1$ in any complex inner product space $H$ (not required to be complete),

$$\left\|\sum_{i=1}^m \sum_{j=1}^n A_{ij} \langle u_i, v_j \rangle\right\| \le \frac{702449}{500000} M,$$

established by `ComplexGrothendieckUB.complex_grothendieck_upper_bound` in `Solution.lean`. Thus $K_G^{\mathbb{C}} \le 702449/500000 = 1.404898$.

## Background and Prior Bounds

Constant `10b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/10b.html) is the smallest constant $C$ satisfying the complex Grothendieck inequality over finite complex matrices and complex Hilbert spaces with unit-circle scalars and unit-sphere vectors. The closed-polydisk scalar hypothesis used here is mathematically equivalent by the maximum modulus principle in each coordinate (not separately formalized; see `formalization.yaml` `fidelity`), while closed-unit-ball vector families are padded to unit vectors inside `GrothendieckCore.lean`.

Selected prior bounds and related work (as of 2026-12-15; on `teorth/optimizationproblems`, an asterisk `*` indicates limited independent verification):

- **G. Pisier (1978)** (`[P1978]`, [doi:10.1016/0022-1236(78)90038-1](https://doi.org/10.1016/0022-1236(78)90038-1)): $K_G^{\mathbb{C}} \le e^{1 - \gamma} \approx 1.5262051$.
- **U. Haagerup (1987)** (`[H1987]`, [doi:10.1007/bf02790792](https://doi.org/10.1007/bf02790792)): $K_G^{\mathbb{C}} \le \frac{8}{\pi(K_0 + 1)} \approx 1.4049091327358$, where $K_0 \approx 0.812558$ is the unique root in $(0, 1)$ of Haagerup's defining integral equation, via complex Gaussian sign-function correlation and Schur products.
- **S. Heilman, C. Jones, and G. Malavolta (2026)** (tracked as `[HJN26]` on `teorth`, [arXiv:2609.25462](https://arxiv.org/abs/2609.25462)): Theorem 1.1 states $1.4 < K_G^{\mathbb{C}} < 1.404898554746$ (and Eq. (6.36) records $4000/2857 < K_G^{\mathbb{C}} < 1.404898554745441$) using mixed rounding with multiple preprocessing branches and perturbed phase functions; both bounds are marked `*` on `teorth/optimizationproblems`.
- **A. Uyar (2026)** ([`aliuyar1234/verified-math-bounds/tree/main/142-complex-grothendieck`](https://github.com/aliuyar1234/verified-math-bounds/tree/main/142-complex-grothendieck), dated 2026-12-05, independent public project not reviewed here): reports a stronger upper bound of $1.404570$ in Lean 4.34.0 and $1.404502384$ via an external exact-arithmetic certificate. Accordingly, the present repository improves numerically on Haagerup (`[H1987]`) and `[HJN26]` rather than claiming the sharpest reported bound overall.
- **S. Guo, E. X. Fang, and J. Lu (2026)** (`[GFL26]`, [arXiv:2609.07000](https://arxiv.org/abs/2609.07000)): lower bound $K_G^{\mathbb{C}} > 1.35584631827168$ (A. Canli independently checked the finite certificate for Proposition 4.1).

Adapting Haagerup's complex Gaussian correlation kernel, Schur-power lifting, and triangle-inequality isolation of the linear term (`haagerup_duality_bound`), this proof combines seven polynomial-preprocessed kernels (`RealRho`) and three 28-term radial kernels evaluated using closed-form Gaussian moments (`ZeroQuad`), with nonnegative weights summing to $999999999995 / 10^{12} = 199999999999 / 200000000000 = 1 - 5 \times 10^{-12} \le 1$. The first four `RealRho` preprocessors (`realRhoPq0`–`realRhoPq3`, carrying weight $999573098407 / 10^{12} = 0.999573098407$, approximately $99.9573\%$ of the total mixture weight) reuse the 15 rational polynomial coefficients of `RHO_1` through `RHO_4` from the companion repository of `[HJN26]` ([`sheilman77/grothendieck_cx`](https://github.com/sheilman77/grothendieck_cx), `audit_sparse6_altgroups.py`), with `RHO_3` negated so all mixture weights are nonnegative. Six refinement branches (`RealRho4`–`RealRho6` and `ZeroQuad0`–`ZeroQuad2`) and re-optimized mixture weights are added here; provenance and upstream license details are documented in [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).

The improvements over the upper bounds of Haagerup and `[HJN26]` are $\approx 1.1133 \times 10^{-5}$ and $5.54745441 \times 10^{-7}$ (relative to Eq. (6.36)'s $1.404898554745441$; $5.54746 \times 10^{-7}$ relative to Theorem 1.1's rounded $1.404898554746$), respectively. In `MasterCert.lean`, at dyadic scale $2^{80} = 1208925819614629174706176$, combining the 0th-term lower endpoint (`860508942377213716053003`), the sum of nonzero head upper bounds (`930759018069599590`), and the weighted tail bound (`97947282784213008`) gives `denomLo = 860507913670912862240405`, satisfying

$$702449 \cdot \texttt{denomLo} - 500000 \cdot 2^{80} = 13642904481814822251845 > 0,$$

so $2^{80}/\texttt{denomLo} \approx 1.4048979683 < 1.404898$ (margin $\approx 3.17 \times 10^{-8}$). The gap to lower bounds is $0.04905168\ldots$ above `[GFL26]` ($1.35584631827168$) and $0.004898$ above the starred candidate lower bound $1.4^*$ of `[HJN26]`. The exact value of $K_G^{\mathbb{C}}$ remains unknown.

## Proof Overview

The proof consists of 174 local modules under `ComplexGrothendieckUB/` (organized into six components, with sharded dyadic data and verifier submodules to bound per-module build memory), with separate entry points `Solution.lean`, `Challenge.lean`, and `AxiomAudit.lean`:

1. **Core reductions, Schur-power lifting, and kernel coefficient bound (`GrothendieckCore`)**:
   Reduces vector families in any complex inner product space to finite-dimensional unit vectors via an orthonormal basis and padding that preserves all cross inner products, lifts Schur powers $w|w|^{2k}$ and real polynomial preprocessors, bounds the higher-order terms by Schur-power lifting, and isolates the linear term via the triangle inequality (`haagerup_duality_bound`).
2. **Complex Gaussian correlation series (`GaussianKernels`, `GaussianBridge`, `GaussianUnitary`, `UnitaryReduction`, `KernelExpansions`)**:
   Derives unitary invariance of the complex Gaussian measure on $\mathbb{C}^d$, the complex Gaussian correlation series, and the branch bound `realRho_branch_bound` for polynomial preprocessing.
3. **Holomorphic Cauchy coefficient estimates (`CauchyTail`, `DiskInterval`, `CauchyEstimate`)**:
   Bounds Taylor coefficients on disks of radius $R > 1$ and obtains exponential tail decay via Cauchy's formula (`realRho_cauchy_theorem`).
4. **28-term radial kernels (`ZeroQuadKernels`, `ZeroQuadDeriv`, `ZeroQuadBranch`)**:
   Defines the 28-term radial basis (`unitSign` plus $t, t^3, t^5$ times $e^{-\lambda t^2}$ for $\lambda = 2^k/16$, $k = 0 \dots 8$), evaluates all 16 ordered pairs of the four basis types in closed form without numerical quadrature, and proves symmetrization (`zeroQuad_branch_bound`) and geometric tail majorants.
5. **Dyadic interval arithmetic with 80 fractional bits (`DyadicCoreInt`, `DyadicCoreRat`, `RatIntervalCert`, `DyadicSeriesCert`, `CertVerifiers`, `MasterMix`)**:
   - Uses arbitrary-precision `Int` endpoints scaled by $2^{80}$; before outward rounding to dyadic endpoints, the initial rational enclosure widths are $10^{-15}$ for $\pi$ and $2 \times 10^{-15}$ for $\sqrt{\pi}$.
   - Verifies cosine circle covers for $\operatorname{Re}(z P(z)^2) \le B$, Horner enclosures for `realRhoPoly`, and chord-convexity enclosures on $[0, 24)$ plus analytic tails for $t \ge 24$.
   - Verifies series coefficients up to each branch's truncation order ($K = 65, 62, 90, 118, 40, 225, 175$ across the seven `RealRho` branches, 782 intervals; $K = 360$ across each of the three `ZeroQuad` branches, 1,083 intervals; 1,865 total). In each `ZeroQuad` branch, orthogonality $\operatorname{Re}(c_f[0]\,\overline{c_g[0]}) = 0$ cancels the slowly decaying `unitSign`–`unitSign` contribution after symmetrization, allowing a geometric bound on the tail from $n = 361$.
   - `ComplexGrothendieckUB.master_mixture_bound` (in `MasterMix.lean`) combines the ten branches with nonnegative weights summing to at most one.
6. **Branch certificates and assembly (`RealRhoCert0`–`RealRhoCert6`, `ZeroQuadCert0`–`ZeroQuadCert2` with sharded data, series, cover, and chord-grid submodules, `MasterCertCheck`, `MasterCert`)**:
   `MasterCertCheck` verifies the final weighted dyadic mixture inequalities in lightweight integer arithmetic, `MasterCert` instantiates `master_mixture_bound` across all ten branch certificates, `Solution.lean` states and proves the main theorem, and `AxiomAudit.lean` prints its axiom dependencies.

## Verification, Scope, and Building

Toolchain: Lean 4.36.0 with Mathlib v4.36.0 (177 `.lean` files total; `Solution.lean` transitively imports the 174 proof modules and does not import `Challenge.lean`).

- `Solution.lean` and its 174 local proof modules contain no `sorry` or `native_decide`; finite checks use `decide +kernel` and `decide`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Certificate verification vs. generation**: Weights and dyadic certificates were obtained by offline optimization (search scripts are not included); Lean verifies the supplied certificates and analytic bounds.
- `SHA256SUMS.txt` covers the 183 files in `upper-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

The default build includes `Challenge.lean`, whose single deliberate Comparator `sorry` placeholder emits one expected warning (`AxiomAudit` is built explicitly via `lake build AxiomAudit`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
