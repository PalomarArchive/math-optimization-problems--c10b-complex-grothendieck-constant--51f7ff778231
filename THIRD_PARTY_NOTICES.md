# Third-Party Notices and Mathematical Parameter Provenance

This repository (`c10b-complex-grothendieck-constant`) is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Copyright (c) 2026 G. Du).

## Baseline Polynomial Preprocessors (`upper-bound-lean/`)

Four of the ten branch preprocessors in `upper-bound-lean/` reuse the rational polynomial coefficients published in the companion repository of Heilman, Jones, and Malavolta (tracked as `[HJN26]` on `teorth/optimizationproblems`):

- **Paper**: Steven Heilman, Chris Jones, and Giulio Malavolta, *Sharper Bounds for the Complex Grothendieck Constant*, [arXiv:2609.25462](https://arxiv.org/abs/2609.25462) (2026).
- **Companion repository**: [`sheilman77/grothendieck_cx`](https://github.com/sheilman77/grothendieck_cx/blob/7139f4cb8d0f30c2eb4c1267c46732a9d5229c3f/audit_sparse6_altgroups.py) (pinned commit `7139f4cb8d0f30c2eb4c1267c46732a9d5229c3f`, `audit_sparse6_altgroups.py`, lines 43–65 for `RHO_1`–`RHO_4`).
- **Upstream license status**: As of 2026-12-15, `sheilman77/grothendieck_cx` contains no explicit `LICENSE` file. No source code from that repository is copied or distributed here; only the 15 mathematical rational coefficients defining the four baseline polynomials are reused:
  - `realRhoPq0` (`upper-bound-lean/ComplexGrothendieckUB/RealRhoCert0CovData.lean`): coincides with `RHO_1` (degrees 0, 1, 4; 3 nonzero coefficients).
  - `realRhoPq1` (`upper-bound-lean/ComplexGrothendieckUB/RealRhoCert1.lean`): coincides with `RHO_2` (degrees 0, 1, 3; 3 nonzero coefficients).
  - `realRhoPq2` (`upper-bound-lean/ComplexGrothendieckUB/RealRhoCert2.lean`): coincides with `-RHO_3` (degrees 0, 1, 3, 4; 4 nonzero coefficients; coefficients negated to absorb the negative weight into the odd preprocessing map $w \mapsto w P(|w|^2)$).
  - `realRhoPq3` (`upper-bound-lean/ComplexGrothendieckUB/RealRhoCert3.lean`): coincides with `RHO_4` (degrees 0, 1, 3, 5, 7; 5 nonzero coefficients).
- **Mixture weights**: These four baseline branches carry weight `999573098407 / 10^12 = 0.999573098407` (approximately `99.9573%` of the total mixture weight `999999999995 / 10^12`). This repository re-optimizes the mixture weights, adds six refinement branches (`RealRho4`–`RealRho6` and `ZeroQuad0`–`ZeroQuad2`, carrying the remaining weight), and formalizes the ten-branch proof in Lean 4.36.0 using dyadic interval arithmetic with 80 fractional bits.
