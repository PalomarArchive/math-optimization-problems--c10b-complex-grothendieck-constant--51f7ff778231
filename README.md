# Complex Grothendieck Constant (`C_10b <= 702449/500000`)

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the unconditional upper bound

$$C_{10b} = K_G^{\mathbb{C}} \le \frac{702449}{500000} = 1.404898$$

on the complex Grothendieck constant (constant `10b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/10b.html)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{10b} \le 702449/500000 = 1.404898$ | `ComplexGrothendieckUB.complex_grothendieck_upper_bound` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, comparison with prior literature, full certificate architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
