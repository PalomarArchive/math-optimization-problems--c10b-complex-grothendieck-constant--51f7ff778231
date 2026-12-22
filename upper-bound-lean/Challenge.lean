module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# An Upper Bound for the Complex Grothendieck Constant (`C_{10b} ≤ 7024483 / 5000000`)

Closed-unit-ball formulation of `teorth/optimizationproblems` entry `10b`:
the closed-polydisk scalar hypothesis agrees with the unit-circle statement on
`constants/10b.md` by the maximum modulus principle in each coordinate (not
separately formalized here), and closed-unit-ball vector families reduce to
finite-dimensional unit vectors by orthogonal padding preserving cross inner
products (see `formalization.yaml` `fidelity`).
For every pair of dimensions `m, n : ℕ`, every complex matrix `A : Fin m → Fin n → ℂ`,
every real `M` bounding the complex polydisk bilinear norm
`‖∑ i, ∑ j, A i j * s i * t j‖ ≤ M` for all `‖s i‖ ≤ 1`, `‖t j‖ ≤ 1`,
and every family of vectors `u : Fin m → H`, `v : Fin n → H` of norm `≤ 1` in any
complex inner product space `H`,
  `‖∑ i, ∑ j, A i j * inner ℂ (u i) (v j)‖ ≤ (7024483 / 5000000) * M`.
-/

@[expose] public section

namespace ComplexGrothendieckUB

/-- Target upper bound `7024483 / 5000000 = 1.4048966` for the complex Grothendieck constant `K_G^ℂ`. -/
noncomputable def c10bUbTarget : ℝ := (7024483 : ℝ) / 5000000

/-- Comparator challenge statement for `K_G^ℂ ≤ 7024483 / 5000000`. The proof is in `Solution.lean`. -/
theorem complex_grothendieck_upper_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m n : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : ∀ (s : Fin m → ℂ) (t : Fin n → ℂ),
      (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖t j‖ ≤ 1) →
      ‖∑ i : Fin m, ∑ j : Fin n, A i j * s i * t j‖ ≤ M)
    (u : Fin m → H) (v : Fin n → H)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ ≤ c10bUbTarget * M := by
  sorry

end ComplexGrothendieckUB
