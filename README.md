# An Upper Bound for the Complex Grothendieck Constant

We formalize the closed-unit-ball complex Grothendieck inequality in Lean 4.36.0 (`Mathlib v4.36.0`) with constant $702449 / 500000 = 1.404898$. By the maximum modulus principle in each scalar coordinate (not separately formalized here), this implies that the complex Grothendieck constant $K_G^{\mathbb{C}}$ ([`teorth/optimizationproblems` entry `10b`](https://teorth.github.io/optimizationproblems/constants/10b.html)) satisfies

$$K_G^{\mathbb{C}} \le \frac{702449}{500000} = 1.404898.$$

- Proof overview, prior bounds, modeling scope, and verification instructions: [`upper-bound-lean/README.md`](upper-bound-lean/README.md)
- Mathematical parameter provenance and upstream notices: [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)
- Main theorem: `ComplexGrothendieckUB.complex_grothendieck_upper_bound` (`upper-bound-lean/Solution.lean`)
- Comparator configuration: [`upper-bound-lean/comparator.json`](upper-bound-lean/comparator.json)

`Solution.lean` and its 174 local proof modules contain no `sorry` or `native_decide`. The main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound` (see `upper-bound-lean/AxiomAudit.lean`). `Challenge.lean` contains the single deliberate Comparator placeholder.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
lake build AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
