module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ComplexGrothendieckUB.MasterCert


@[expose] public section

namespace ComplexGrothendieckUB

noncomputable def c10bUbTarget : ℝ := (7024483 : ℝ) / 5000000

theorem complex_grothendieck_upper_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m n : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : ∀ (s : Fin m → ℂ) (t : Fin n → ℂ),
      (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖t j‖ ≤ 1) →
      ‖∑ i : Fin m, ∑ j : Fin n, A i j * s i * t j‖ ≤ M)
    (u : Fin m → H) (v : Fin n → H)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ ≤ c10bUbTarget * M := by
  exact (norm_sum_inner_general_le_hilbertSup A u v hu hv).trans
    (complex_grothendieck_hilbertSup_bound A M hA)

end ComplexGrothendieckUB
