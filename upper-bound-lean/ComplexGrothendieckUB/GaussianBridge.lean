module

public import ComplexGrothendieckUB.CauchyTail
import ComplexGrothendieckUB.RealRhoCert5_C0
import ComplexGrothendieckUB.RealRhoCert7


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

noncomputable def realProdToComplex (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem norm_sq_realProdToComplex (p : ℝ × ℝ) :
    ‖realProdToComplex p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [realProdToComplex, Complex.normSq_apply, sq]

theorem measurable_realProdToComplex : Measurable realProdToComplex := by
  unfold realProdToComplex
  exact (Complex.continuous_ofReal.comp continuous_fst).measurable.add
    ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const)

noncomputable def cplxGauss : Measure ℂ :=
  Measure.map realProdToComplex (realGaussHalf.prod realGaussHalf)

instance : IsProbabilityMeasure cplxGauss :=
  ⟨by rw [cplxGauss, Measure.map_apply measurable_realProdToComplex MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem integral_exp_neg_mul_sub_sq (a c : ℝ) :
    ∫ x : ℝ, Real.exp (-a * (x - c) ^ 2) = Real.sqrt (Real.pi / a) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) c]
  exact integral_gaussian a

theorem integral_sub_mul_exp_neg_mul_sub_sq (a c : ℝ) :
    ∫ x : ℝ, (x - c) * Real.exp (-a * (x - c) ^ 2) = 0 := by
  rw [integral_sub_right_eq_self (fun x : ℝ => x * Real.exp (-a * x ^ 2)) c]
  have hodd : ∫ x : ℝ, x * Real.exp (-a * x ^ 2) = - ∫ x : ℝ, x * Real.exp (-a * x ^ 2) := by
    conv_lhs => rw [← integral_neg_eq_self (fun x : ℝ => x * Real.exp (-a * x ^ 2))]
    simp [neg_mul, integral_neg]
  linarith

theorem complete_sq_complex (z₁ z₂ w : ℂ) {σ t₂ : ℝ} (_hσ : σ ^ 2 = 1 - ‖w‖ ^ 2) (ht₂ : 0 ≤ t₂) :
    let a : ℝ := 1 + t₂ * σ ^ 2
    let c : ℂ := -(((t₂ * σ / a : ℝ) : ℂ) * star w * z₁)
    ‖z₂‖ ^ 2 + t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2 =
      a * ‖z₂ - c‖ ^ 2 + (t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2 := by
  intro a c
  have ha_pos : 0 < a := by
    have : 0 ≤ t₂ * σ ^ 2 := mul_nonneg ht₂ (sq_nonneg σ)
    linarith
  have h1 : ∀ u : ℂ, ‖u‖ ^ 2 = Complex.normSq u := fun u => (Complex.normSq_eq_norm_sq u).symm
  rw [h1, h1, h1, h1, h1]
  simp only [c, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [ha_pos.ne']
  dsimp only [a]
  ring

theorem exponent_combine_eq (t₁ t₂ nw2 σ2 : ℝ) (hσ : σ2 = 1 - nw2) (ha : 1 + t₂ * σ2 ≠ 0) :
    1 + t₁ + t₂ * nw2 / (1 + t₂ * σ2) =
      ((1 + t₁) * (1 + t₂) - t₁ * t₂ * nw2) / (1 + t₂ * σ2) := by
  field_simp [ha]
  rw [hσ]
  ring

end ComplexGrothendieckUB
