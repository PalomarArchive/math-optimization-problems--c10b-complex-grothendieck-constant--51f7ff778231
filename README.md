# An Upper Bound for the Complex Grothendieck Constant

We prove the closed-unit-ball complex Grothendieck inequality in Lean 4.36.0 (`Mathlib v4.36.0`) with constant $702449 / 500000 = 1.404898$, implying for [`teorth/optimizationproblems` entry `10b`](https://teorth.github.io/optimizationproblems/constants/10b.html):

$$K_G^{\mathbb{C}} \le \frac{702449}{500000} = 1.404898.$$

Equivalence with the unit-circle scalar formulation follows by coordinate-wise affinity / maximum modulus (not separately formalized here). Ali Uyar (2026, commit `446dcfe6`) independently reports smaller upper bounds of $1.404570$ in Lean 4.34.0 and $1.404502384$ via external exact arithmetic (see [`upper-bound-lean/README.md`](upper-bound-lean/README.md)).

- Proof overview, prior bounds, modeling scope, and verification instructions: [`upper-bound-lean/README.md`](upper-bound-lean/README.md)
- Mathematical parameter provenance and upstream notices: [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)
- Main theorem: `ComplexGrothendieckUB.complex_grothendieck_upper_bound` (`upper-bound-lean/Solution.lean`)
- Comparator configuration: [`upper-bound-lean/comparator.json`](upper-bound-lean/comparator.json)

The sole `sorry` placeholder is in `Challenge.lean` (not imported by `Solution.lean`); axiom dependencies are printed by `upper-bound-lean/AxiomAudit.lean`.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
lake build AxiomAudit
```

Prepared with AI assistance (see [`upper-bound-lean/formalization.yaml`](upper-bound-lean/formalization.yaml)).

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
