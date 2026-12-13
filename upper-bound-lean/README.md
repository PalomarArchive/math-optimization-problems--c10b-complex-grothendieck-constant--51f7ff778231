# ComplexGrothendieckUB: Rational Upper Bound on the Complex Grothendieck Constant (`C_10b`)

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `ComplexGrothendieckUB.complex_grothendieck_upper_bound`: for every $m, n \in \mathbb{N}$, every complex matrix $A \in \mathbb{C}^{m \times n}$ with complex polydisk bilinear norm $\le M$, and every family of vectors $u_1, \dots, u_m, v_1, \dots, v_n$ of norm $\le 1$ in any complex inner product space $H$,

$$\left\|\sum_{i=1}^m \sum_{j=1}^n A_{ij} \langle u_i, v_j \rangle\right\| \le \frac{702449}{500000} M,$$

establishing $C_{10b} = K_G^{\mathbb{C}} \le 702449 / 500000 = 1.404898$. All arguments rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Comparison with Prior Literature

The complex Grothendieck constant $C_{10b} = K_G^{\mathbb{C}}$, tracked as constant `10b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/10b.html), is the smallest constant $C$ satisfying the complex Grothendieck inequality above for all finite complex matrices and all complex Hilbert spaces:

- **Pisier (1978)** (`[P1978]`, [doi:10.1016/0022-1236(78)90038-1](https://doi.org/10.1016/0022-1236(78)90038-1)) proved $K_G^{\mathbb{C}} \le e^{1 - \gamma} \approx 1.52621$.
- **Haagerup (1987)** (`[H1987]`, [doi:10.1007/bf02790792](https://doi.org/10.1007/bf02790792)) introduced the complex Gaussian sign-function and Schur-inversion method to prove $K_G^{\mathbb{C}} \le \frac{8}{\pi(K_0 + 1)} \approx 1.40490913$.
- **Heilman, Jones, and Malavolta (2026)** (`[HJN26]`, [arXiv:2609.25462](https://arxiv.org/abs/2609.25462)) reported a candidate upper bound of $1.404898554746$ and candidate lower bound of $1.4$ (marked with an asterisk `*` on `teorth/optimizationproblems` to indicate unrefereed candidate entries).
- **Guo, Fang, and Lu (2026)** (`[GFL26]`, [arXiv:2609.07000](https://arxiv.org/abs/2609.07000)) established the independently replayed lower bound $1.35584631827168$.

Adapting Haagerup's (1987) complex Gaussian duality framework, this proof uses a convex mixture of seven real polynomial-preprocessed branches (`RealRho`) and three analytic complex radial polynomial-moment branches (`ZeroQuad`) to establish:

$$C_{10b} \le \frac{702449}{500000} = 1.404898 < 1.40490913,$$

which improves Haagerup's bound and also lies below the unrefereed candidate bound $1.404898554746$ of `[HJN26]`.

## Proof Architecture

The Lean project contains 45 `.lean` source files (`Solution.lean` imports `ComplexGrothendieckUB.MasterCert`, never `Challenge.lean`, and `AxiomAudit.lean` audits axioms) across six stages:

1. **Core Reductions & Haagerup Dual Inversion (`GrothendieckCore`)**:
   Reduces arbitrary complex inner product spaces to finite-dimensional unit vectors via orthonormal bases and isometric padding, lifts Schur powers $w |w|^{2k}$ via tensor powers, lifts real polynomial preprocessors on the unit disk, and proves Haagerup's dual inversion lemma `haagerup_duality_bound`.
2. **Complex Gaussian Unitary Invariance & Bivariate Kernels (`GaussianKernels`, `GaussianBridge`, `GaussianUnitary`, `UnitaryReduction`, `KernelExpansions`)**:
   Establishes unitary invariance of the standard complex Gaussian product measure on $\mathbb{C}^d$, represents the `unitSign` factors via auxiliary real Gaussian integrals, applies Fubini and the bivariate exponential kernel, evaluates the resulting coefficient integrals via tangent substitution and a sine-power recurrence, and establishes `realRho_branch_bound`.
3. **Holomorphic Cauchy Coefficient Estimates (`CauchyTail`, `DiskInterval`, `CauchyEstimate`)**:
   Proves the real binomial series via an elementary ODE, establishes holomorphicity and uniform disk bounds for `realRhoIntegral P` on disks of radius $R > 1$, matches exact Taylor coefficients up to degree $K$, and derives exponential Cauchy tail decay (`realRho_cauchy_theorem`).
4. **Analytic 28-Term Complex Radial Basis Kernels (`ZeroQuadKernels`, `ZeroQuadDeriv`, `ZeroQuadBranch`)**:
   Establishes polynomial moment integrability, conjugate-transpose symmetry, parameter differentiation under both the Gaussian integral and Schur series (`step_left_deriv`), all 16 bivariate basis pair kernels, the symmetrized branch bound (`zeroQuad_branch_bound`), and ratio-decay geometric majorants.
5. **80-Bit Fixed-Precision Dyadic Interval Verifiers (`RatIntervalCert`, `DyadicSeriesCert`, `CertVerifiers`, `MasterMix`)**:
   Implements dyadic intervals with integer endpoints scaled by $2^{80}$ (represented as `Int × Int` pairs), cosine circle covers for $\operatorname{Re}(z P(z)^2) \le B$, pure-`List` Horner-rule enclosures for `realRhoPoly`, second-order chord-convexity disk enclosures for `zqRadial` on $[0, 24)$ plus analytic $t \ge 24$ tails, forward-pass dyadic enclosures for `zqSeriesCoeff` ($n \le 360$) plus closed-form ratio-decay tails ($n \ge 361$) — where each of the three `ZeroQuad` branch certificates verifies the exact identity $\operatorname{Re}(c_f[0] \cdot \overline{c_g[0]}) = 0$ cancelling the product of the two `unitSign` components so the geometric majorant applies from index $n \ge 361$ — and the master convex-mixture inversion theorem (`master_mixture_bound`).
6. **Branch Certificates, Master Assembly & Axiom Audit (`RealRhoCert0`–`RealRhoCert6`, `ZeroQuadCert0`–`ZeroQuadCert2` + `Data`/`F1`/`F2`/`G1`/`G2` shards, `MasterCert`, `Solution`, `AxiomAudit`)**:
   Verifies all seven `RealRho` branches, all three `ZeroQuad` branches, and the combined convex mixture inside the Lean 4.36.0 kernel, proving `ComplexGrothendieckUB.complex_grothendieck_upper_bound`.

### Arithmetic and Tactics

All seven `RealRho` branch certificates, three sharded `ZeroQuad` branch certificates, and the master mixture inequality are verified inside the Lean 4.36.0 kernel using `decide +kernel` and `decide` (without `native_decide`); complex-Gaussian, Cauchy-estimate, and dyadic-interval soundness proofs use `omega`, `simp`, `ring`, `linarith`, `positivity`, `nlinarith`, `norm_num`, and `field_simp`.

## Scope & Limitations

- The theorem holds unconditionally for all $m, n \in \mathbb{N}$, all complex matrices $A \in \mathbb{C}^{m \times n}$, and any (finite- or infinite-dimensional) complex inner product space $H$ under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Offline numerical optimization of the ten-branch rational weights lies outside Lean; every circle cover, chord-convexity disk enclosure, 80-bit dyadic series table, Cauchy/ratio-decay tail, and mixture inequality is verified inside Lean 4.36.0.
- The upper bound $C_{10b} \le 1.404898$ remains above known lower bounds ($1.355846\ldots$ and the candidate lower bound $1.4$ of `[HJN26]`) and does not determine the exact value of $K_G^{\mathbb{C}}$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
