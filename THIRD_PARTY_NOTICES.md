# Third-Party Notices and Mathematical Parameter Provenance

This repository (`c10b-complex-grothendieck-constant`) is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Copyright (c) 2026 G. Du).

## Baseline Polynomial Preprocessors (`upper-bound-lean/`)

All 45 Lean 4.36.0 source files, dyadic interval verifiers, six refinement branches (`RealRho4`–`RealRho6`, `ZeroQuad0`–`ZeroQuad2`), and mixture weights in this repository are newly authored. Zero lines of source code are copied from any external repository.

Four of the ten branch preprocessors reuse exact mathematical rational polynomial coefficients published in the companion repository of Heilman, Jones, and Malavolta (`[HJN26]`):

- **Paper**: Steven Heilman, Chris Jones, and Giulio Malavolta, *Sharper Bounds for the Complex Grothendieck Constant*, [arXiv:2609.25462](https://arxiv.org/abs/2609.25462) (2026).
- **Companion repository**: [`sheilman77/grothendieck_cx`](https://github.com/sheilman77/grothendieck_cx) (`audit_sparse6_altgroups.py`, lines 43–85).
- **Upstream license status**: As of 2026-12-15, `sheilman77/grothendieck_cx` contains no explicit `LICENSE` file. No source code from that repository is copied or distributed here; only the 15 mathematical rational coefficients defining the four baseline polynomials are reused:
  - `realRhoPq0` (`RealRhoCert0.lean`): coincides with `RHO_1` (degrees 0, 1, 4; 3 nonzero coefficients).
  - `realRhoPq1` (`RealRhoCert1.lean`): coincides with `RHO_2` (degrees 0, 1, 3; 3 nonzero coefficients).
  - `realRhoPq2` (`RealRhoCert2.lean`): coincides with `-RHO_3` (degrees 0, 1, 3, 4; 4 nonzero coefficients, sign absorbed into the odd polynomial so the branch weight is positive).
  - `realRhoPq3` (`RealRhoCert3.lean`): coincides with `RHO_4` (degrees 0, 1, 3, 5, 7; 5 nonzero coefficients).
- **Weight share and new contributions**: These four baseline branches carry `999573098407 / 10^12 = 0.999573098407` (`99.9573098407%` of the mixture weight). This repository re-optimizes the mixture weights, adds six refinement branches (`RealRho4`–`RealRho6` and `ZeroQuad0`–`ZeroQuad2`, carrying the remaining weight), and supplies an independent Lean 4.36.0 formalization using 80-bit dyadic interval arithmetic.
