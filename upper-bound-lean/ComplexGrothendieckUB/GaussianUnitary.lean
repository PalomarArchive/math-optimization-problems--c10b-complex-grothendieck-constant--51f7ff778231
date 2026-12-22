module

public import ComplexGrothendieckUB.GaussianBridge
import ComplexGrothendieckUB.RealRhoCert0
import ComplexGrothendieckUB.MasterCertCheck


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

theorem integral_realGaussHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x : ℝ, f x ∂realGaussHalf =
      (1 / Real.sqrt Real.pi) • ∫ x : ℝ, Real.exp (-x ^ 2) • f x := by
  unfold realGaussHalf
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma integral_complex_ofReal {g : ℝ → ℝ} :
    ∫ x : ℝ, (g x : ℂ) = ((∫ x : ℝ, g x : ℝ) : ℂ) := by
  exact integral_ofReal

theorem integral_complex_exp_shift {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ x : ℝ, ∫ y : ℝ, Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) = Real.pi / a := by
  have hnorm : ∀ x y : ℝ,
      ‖realProdToComplex (x, y) - c‖ ^ 2 = (x - c.re) ^ 2 + (y - c.im) ^ 2 := by
    intro x y
    rw [← Complex.normSq_eq_norm_sq]
    simp [realProdToComplex, Complex.normSq_apply, sq]
  have hsplit : ∀ x y : ℝ,
      Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) =
      Real.exp (-a * (x - c.re) ^ 2) * Real.exp (-a * (y - c.im) ^ 2) := by
    intro x y
    rw [hnorm, ← Real.exp_add]
    congr 1; ring
  simp_rw [hsplit, integral_const_mul, integral_exp_neg_mul_sub_sq a, integral_mul_const]
  rw [integral_exp_neg_mul_sub_sq a, Real.mul_self_sqrt (by positivity)]

theorem integral_complex_sub_mul_exp_shift {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ x : ℝ, ∫ y : ℝ,
      (realProdToComplex (x, y) - c) *
        (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) = 0 := by
  have hnorm : ∀ x y : ℝ,
      ‖realProdToComplex (x, y) - c‖ ^ 2 = (x - c.re) ^ 2 + (y - c.im) ^ 2 := by
    intro x y
    rw [← Complex.normSq_eq_norm_sq]
    simp [realProdToComplex, Complex.normSq_apply, sq]
  have hdecomp : ∀ x y : ℝ,
      (realProdToComplex (x, y) - c) *
        (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) =
      (((x - c.re) * Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-a * (y - c.im) ^ 2) : ℝ) : ℂ) +
      Complex.I * ((Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        (((y - c.im) * Real.exp (-a * (y - c.im) ^ 2) : ℝ) : ℂ) := by
    intro x y
    have hexp : Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) =
        Real.exp (-a * (x - c.re) ^ 2) * Real.exp (-a * (y - c.im) ^ 2) := by
      rw [hnorm, ← Real.exp_add]; congr 1; ring
    have hsub : realProdToComplex (x, y) - c =
        ((x - c.re : ℝ) : ℂ) + ((y - c.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [realProdToComplex]
    rw [hexp, hsub]
    push_cast
    ring
  simp_rw [hdecomp]
  have hint_y1 : ∀ x : ℝ, Integrable (fun y : ℝ =>
      (((x - c.re) * Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-a * (y - c.im) ^ 2) : ℝ) : ℂ)) := by
    intro x
    have h1 : Integrable (fun y : ℝ => Real.exp (-a * (y - c.im) ^ 2)) :=
      (integrable_exp_neg_mul_sq ha).comp_sub_right c.im
    exact (Complex.ofRealCLM.integrable_comp h1).const_mul _
  have hint_y2 : ∀ x : ℝ, Integrable (fun y : ℝ =>
      Complex.I * ((Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        (((y - c.im) * Real.exp (-a * (y - c.im) ^ 2) : ℝ) : ℂ)) := by
    intro x
    have h1 : Integrable (fun y : ℝ => (y - c.im) * Real.exp (-a * (y - c.im) ^ 2)) :=
      (integrable_mul_exp_neg_mul_sq ha).comp_sub_right c.im
    exact (Complex.ofRealCLM.integrable_comp h1).const_mul _
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, ((((x - c.re) * Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-a * (y - c.im) ^ 2) : ℝ) : ℂ) +
        Complex.I * ((Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        (((y - c.im) * Real.exp (-a * (y - c.im) ^ 2) : ℝ) : ℂ)) =
      (((x - c.re) * Real.exp (-a * (x - c.re) ^ 2) : ℝ) : ℂ) *
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    intro x
    rw [integral_add (hint_y1 x) (hint_y2 x), integral_const_mul, integral_const_mul]
    rw [integral_complex_ofReal (g := fun a_1 : ℝ => Real.exp (-a * (a_1 - c.im) ^ 2))]
    rw [integral_complex_ofReal (g := fun a_1 : ℝ => (a_1 - c.im) * Real.exp (-a * (a_1 - c.im) ^ 2))]
    rw [integral_exp_neg_mul_sub_sq a, integral_sub_mul_exp_neg_mul_sub_sq a]
    simp
  simp_rw [hinner, integral_mul_const]
  rw [integral_complex_ofReal (g := fun a_1 : ℝ => (a_1 - c.re) * Real.exp (-a * (a_1 - c.re) ^ 2))]
  rw [integral_sub_mul_exp_neg_mul_sub_sq a]
  simp

theorem integral_realGauss_sq_mul_exp {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  let F : ℝ → ℝ := fun x => -(x / (2 * a)) * Real.exp (-a * x ^ 2)
  let g : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-a * x ^ 2) - (1 / (2 * a)) * Real.exp (-a * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (g x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t / (2 * a))) (-(1 / (2 * a))) x := by
      have h := ((hasDerivAt_id x).div_const (2 * a)).neg
      change HasDerivAt (fun t : ℝ => -(t / (2 * a))) _ x at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x ^ (2 - 1)))) x := by
      have h := (Real.hasDerivAt_exp (-a * x ^ 2)).comp x ((hasDerivAt_pow 2 x).const_mul (-a))
      have hfun : (Real.exp ∘ fun t : ℝ => -a * t ^ 2) = fun t : ℝ => Real.exp (-a * t ^ 2) := rfl
      rw [hfun] at h
      simpa using h
    have h3 := h1.mul h2
    change HasDerivAt F _ x at h3
    convert h3 using 1
    dsimp only [g]
    have hne : a ≠ 0 := ha.ne'
    field_simp [hne]
    ring
  have hbound : ∀ x : ℝ, x ≠ 0 → ‖F x‖ ≤ 1 / (2 * a ^ 2 * |x|) := by
    intro x hx
    have hax : 0 < a * x ^ 2 := mul_pos ha (sq_pos_of_ne_zero hx)
    have hexp : a * x ^ 2 ≤ Real.exp (a * x ^ 2) := by
      have := Real.add_one_le_exp (a * x ^ 2); linarith
    have hexp_neg : Real.exp (-a * x ^ 2) ≤ 1 / (a * x ^ 2) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ hax hexp
    have hnormF : ‖F x‖ = (|x| / (2 * a)) * Real.exp (-a * x ^ 2) := by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by linarith : (0 : ℝ) < 2 * a)]
    rw [hnormF]
    calc (|x| / (2 * a)) * Real.exp (-a * x ^ 2)
        ≤ (|x| / (2 * a)) * (1 / (a * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = 1 / (2 * a ^ 2 * |x|) := by
          have habs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          have hne_x : |x| ≠ 0 := abs_ne_zero.mpr hx
          rw [habs]; field_simp [ha.ne', hne_x]
  have htend_top : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun x : ℝ => (2 * a ^ 2)⁻¹ * x⁻¹) atTop (nhds ((2 * a ^ 2)⁻¹ * 0)) :=
        tendsto_inv_atTop_zero.const_mul _
      simpa [mul_zero] using h1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hbound x hx.ne').trans (le_of_eq (by rw [abs_of_pos hx]; field_simp [ha.ne', hx.ne']))
  have htend_bot : Tendsto F atBot (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun x : ℝ => (2 * a ^ 2)⁻¹ * (-x)⁻¹) atBot (nhds ((2 * a ^ 2)⁻¹ * 0)) :=
        (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).const_mul _
      simpa [mul_zero] using h1)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (hbound x hx.ne).trans (le_of_eq (by rw [abs_of_neg hx]; field_simp [ha.ne', hx.ne]))
  have hint_sq : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_two] using h
  have hint_exp : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hint_g : Integrable g := hint_sq.sub (hint_exp.const_mul _)
  have hzero : ∫ x : ℝ, g x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hint_g htend_bot htend_top
    simpa using h
  have hsub : ∫ x : ℝ, g x =
      (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) - (1 / (2 * a)) * (∫ x : ℝ, Real.exp (-a * x ^ 2)) := by
    dsimp only [g]
    rw [integral_sub hint_sq (hint_exp.const_mul _), integral_const_mul]
  rw [hzero, integral_gaussian a] at hsub
  have hdiv : (1 / (2 * a)) * Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / a) / (2 * a) := by ring
  linarith

theorem integral_complex_norm_sq_mul_exp {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, ∫ y : ℝ,
      ‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-a * ‖realProdToComplex (x, y)‖ ^ 2) =
      Real.pi / a ^ 2 := by
  have hdecomp : ∀ x y : ℝ,
      ‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-a * ‖realProdToComplex (x, y)‖ ^ 2) =
      (x ^ 2 * Real.exp (-a * x ^ 2)) * Real.exp (-a * y ^ 2) +
      Real.exp (-a * x ^ 2) * (y ^ 2 * Real.exp (-a * y ^ 2)) := by
    intro x y
    rw [norm_sq_realProdToComplex]
    dsimp only
    rw [show -a * (x ^ 2 + y ^ 2) = -a * x ^ 2 + -a * y ^ 2 by ring, Real.exp_add]
    ring
  simp_rw [hdecomp]
  have hint_sq : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_two] using h
  have hint_exp : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, ((x ^ 2 * Real.exp (-a * x ^ 2)) * Real.exp (-a * y ^ 2) +
        Real.exp (-a * x ^ 2) * (y ^ 2 * Real.exp (-a * y ^ 2))) =
      (x ^ 2 * Real.exp (-a * x ^ 2)) * Real.sqrt (Real.pi / a) +
      Real.exp (-a * x ^ 2) * (Real.sqrt (Real.pi / a) / (2 * a)) := by
    intro x
    rw [integral_add (hint_exp.const_mul _) (hint_sq.const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussian a,
      integral_realGauss_sq_mul_exp ha]
  simp_rw [hinner]
  rw [integral_add (hint_sq.mul_const _) (hint_exp.mul_const _),
    integral_mul_const, integral_mul_const, integral_realGauss_sq_mul_exp ha, integral_gaussian a]
  have hsq : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a) = Real.pi / a :=
    Real.mul_self_sqrt (by positivity)
  have hne : a ≠ 0 := ha.ne'
  calc Real.sqrt (Real.pi / a) / (2 * a) * Real.sqrt (Real.pi / a) +
        Real.sqrt (Real.pi / a) * (Real.sqrt (Real.pi / a) / (2 * a))
      = (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a)) / a := by field_simp [hne]; ring
    _ = (Real.pi / a) / a := by rw [hsq]
    _ = Real.pi / a ^ 2 := by rw [div_div, sq]

theorem integral_cplxGauss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (hf : AEStronglyMeasurable f cplxGauss)
    (hint : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) • f (realProdToComplex p))
      (volume.prod volume)) :
    ∫ z : ℂ, f z ∂cplxGauss =
      (1 / Real.pi) • ∫ x : ℝ, ∫ y : ℝ,
        Real.exp (-‖realProdToComplex (x, y)‖ ^ 2) • f (realProdToComplex (x, y)) := by
  unfold cplxGauss
  rw [integral_map measurable_realProdToComplex.aemeasurable hf]
  have hprod : Integrable (fun p : ℝ × ℝ => f (realProdToComplex p)) (realGaussHalf.prod realGaussHalf) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f (realProdToComplex p))
        (realGaussHalf.prod realGaussHalf) :=
      hf.comp_measurable measurable_realProdToComplex
    have hprod_eq : realGaussHalf.prod realGaussHalf =
        (ENNReal.ofReal (1 / Real.pi)) •
          (volume.prod volume).withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))) := by
      refine Measure.ext_prod fun {s t} hs ht => ?_
      rw [Measure.prod_prod, smul_apply, smul_eq_mul, withDensity_apply _ (hs.prod ht)]
      unfold realGaussHalf
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ ht]
      have hmul_c : ENNReal.ofReal (1 / Real.sqrt Real.pi) * ENNReal.ofReal (1 / Real.sqrt Real.pi) =
          ENNReal.ofReal (1 / Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div, Real.mul_self_sqrt Real.pi_pos.le]
      have hprod_int : (∫⁻ x in s, ENNReal.ofReal (Real.exp (-x ^ 2))) *
          (∫⁻ y in t, ENNReal.ofReal (Real.exp (-y ^ 2))) =
          ∫⁻ p in s ×ˢ t, ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) ∂(volume.prod volume) := by
        rw [← Measure.prod_restrict s t, ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
        refine lintegral_congr fun p => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      calc (ENNReal.ofReal (1 / Real.sqrt Real.pi) * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-x ^ 2))) *
            (ENNReal.ofReal (1 / Real.sqrt Real.pi) * ∫⁻ y in t, ENNReal.ofReal (Real.exp (-y ^ 2)))
          = (ENNReal.ofReal (1 / Real.sqrt Real.pi) * ENNReal.ofReal (1 / Real.sqrt Real.pi)) *
            ((∫⁻ x in s, ENNReal.ofReal (Real.exp (-x ^ 2))) *
              (∫⁻ y in t, ENNReal.ofReal (Real.exp (-y ^ 2)))) := by ring
        _ = ENNReal.ofReal (1 / Real.pi) *
            ∫⁻ p in s ×ˢ t, ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) ∂(volume.prod volume) := by
            rw [hmul_c, hprod_int]
    rw [hprod_eq, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
    have hdens : (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))) =
        (fun p : ℝ × ℝ => ((Real.toNNReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) : NNReal) : ENNReal)) := by
      ext p; rfl
    rw [hdens, integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
    simpa [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le] using hint
  rw [integral_prod _ hprod]
  simp_rw [integral_realGaussHalf, smul_comm (Real.exp _) (1 / Real.sqrt Real.pi)]
  rw [integral_smul, smul_smul, one_div_mul_one_div, Real.mul_self_sqrt Real.pi_pos.le]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_smul, ← Real.exp_add, norm_sq_realProdToComplex]
  congr 2; ring

theorem bivariate_exp_kernel {w : ℂ} (hw : ‖w‖ ≤ 1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      z₁ * star (star w * z₁ + (σ : ℂ) * z₂) *
        (Real.exp (-t₁ * ‖z₁‖ ^ 2 - t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2) : ℂ)
      ∂cplxGauss ∂cplxGauss =
      w / ((((1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
  intro σ
  have h1mw : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hσ2 : σ ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt h1mw
  let a : ℝ := 1 + t₂ * σ ^ 2
  have ha_pos : 0 < a := by
    have : 0 ≤ t₂ * σ ^ 2 := mul_nonneg ht₂ (sq_nonneg σ)
    linarith
  let b : ℝ := 1 + t₁ + t₂ * ‖w‖ ^ 2 / a
  have hb_eq : b = ((1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2) / a :=
    exponent_combine_eq t₁ t₂ (‖w‖ ^ 2) (σ ^ 2) hσ2 ha_pos.ne'
  have hden_pos : 0 < (1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2 := by
    have hle : t₁ * t₂ * ‖w‖ ^ 2 ≤ t₁ * t₂ := by
      have : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      nlinarith [mul_nonneg ht₁ ht₂]
    nlinarith
  have hb_pos : 0 < b := by rw [hb_eq]; exact div_pos hden_pos ha_pos
  have hinner : ∀ z₁ : ℂ,
      (∫ z₂ : ℂ,
        z₁ * star (star w * z₁ + (σ : ℂ) * z₂) *
          (Real.exp (-t₁ * ‖z₁‖ ^ 2 - t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2) : ℂ)
        ∂cplxGauss) =
      (w / ((a ^ 2 : ℝ) : ℂ)) * ((‖z₁‖ ^ 2 * Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℝ) : ℂ) := by
    intro z₁
    let c : ℂ := -(((t₂ * σ / a : ℝ) : ℂ) * star w * z₁)
    let f₂ : ℂ → ℂ := fun z₂ =>
      z₁ * star (star w * z₁ + (σ : ℂ) * z₂) *
        (Real.exp (-t₁ * ‖z₁‖ ^ 2 - t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2) : ℂ)
    have hrew : ∀ z₂ : ℂ,
        Real.exp (-‖z₂‖ ^ 2) • f₂ z₂ =
          (Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℂ) *
            ((w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-a * ‖z₂ - c‖ ^ 2) : ℂ) +
             z₁ * (σ : ℂ) * star (z₂ - c) * (Real.exp (-a * ‖z₂ - c‖ ^ 2) : ℂ)) := by
      intro z₂
      have hsq := complete_sq_complex z₁ z₂ w hσ2 ht₂
      have hexp : Real.exp (-‖z₂‖ ^ 2) * Real.exp (-t₁ * ‖z₁‖ ^ 2 - t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2) =
          Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) * Real.exp (-a * ‖z₂ - c‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; linarith
      have hlin : star (star w * z₁ + (σ : ℂ) * z₂) =
          (w / (a : ℂ)) * star z₁ + (σ : ℂ) * star (z₂ - c) := by
        simp only [c, star_add, star_mul, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_conj, sub_neg_eq_add]
        rw [Complex.ofReal_div, Complex.ofReal_mul]
        have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
        have ha_eq : (a : ℂ) = 1 + (t₂ : ℂ) * (σ : ℂ) ^ 2 := by push_cast [a]; ring
        field_simp [haC]
        rw [ha_eq]
        ring
      have hz1sq : z₁ * star z₁ = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq]
        simpa [Complex.star_def] using Complex.mul_conj z₁
      simp only [f₂, Complex.real_smul]
      calc (Real.exp (-‖z₂‖ ^ 2) : ℂ) *
            (z₁ * star (star w * z₁ + (σ : ℂ) * z₂) *
              (Real.exp (-t₁ * ‖z₁‖ ^ 2 - t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2) : ℂ))
          = (Real.exp (-‖z₂‖ ^ 2) * Real.exp (-t₁ * ‖z₁‖ ^ 2 - t₂ * ‖star w * z₁ + (σ : ℂ) * z₂‖ ^ 2) : ℝ) *
              (z₁ * star (star w * z₁ + (σ : ℂ) * z₂)) := by push_cast; ring
        _ = ((Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) * Real.exp (-a * ‖z₂ - c‖ ^ 2) : ℝ) : ℂ) *
              (z₁ * ((w / (a : ℂ)) * star z₁ + (σ : ℂ) * star (z₂ - c))) := by rw [hexp, hlin]
        _ = (Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℂ) *
              ((w / (a : ℂ)) * (z₁ * star z₁) * (Real.exp (-a * ‖z₂ - c‖ ^ 2) : ℂ) +
               z₁ * (σ : ℂ) * star (z₂ - c) * (Real.exp (-a * ‖z₂ - c‖ ^ 2) : ℂ)) := by push_cast; ring
        _ = _ := by rw [hz1sq]
    have hterm1_int : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (-a * ‖realProdToComplex p - c‖ ^ 2) : ℂ)) (volume.prod volume) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-a * (x - c.re) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.re
      have h2 : Integrable (fun y : ℝ => Real.exp (-a * (y - c.im) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.im
      have hp : Integrable (fun p : ℝ × ℝ =>
          Real.exp (-a * (p.1 - c.re) ^ 2) * Real.exp (-a * (p.2 - c.im) ^ 2)) (volume.prod volume) :=
        h1.mul_prod h2
      refine (Complex.ofRealCLM.integrable_comp hp).congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Complex.ofRealCLM_apply]
      congr 1
      rw [← Real.exp_add, ← Complex.normSq_eq_norm_sq]
      simp only [realProdToComplex, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im]
      congr 1; ring
    have hterm2_int : Integrable (fun p : ℝ × ℝ =>
        star (realProdToComplex p - c) * (Real.exp (-a * ‖realProdToComplex p - c‖ ^ 2) : ℂ))
        (volume.prod volume) := by
      have hx0 : Integrable (fun x : ℝ => Real.exp (-a * (x - c.re) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.re
      have hx1 : Integrable (fun x : ℝ => (x - c.re) * Real.exp (-a * (x - c.re) ^ 2)) volume :=
        (integrable_mul_exp_neg_mul_sq ha_pos).comp_sub_right c.re
      have hy0 : Integrable (fun y : ℝ => Real.exp (-a * (y - c.im) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.im
      have hy1 : Integrable (fun y : ℝ => (y - c.im) * Real.exp (-a * (y - c.im) ^ 2)) volume :=
        (integrable_mul_exp_neg_mul_sq ha_pos).comp_sub_right c.im
      have hA := Complex.ofRealCLM.integrable_comp (hx1.mul_prod hy0)
      have hB := (Complex.ofRealCLM.integrable_comp (hx0.mul_prod hy1)).const_mul (-Complex.I)
      refine (hA.add hB).congr (Filter.Eventually.of_forall fun p => ?_)
      have hexp : Real.exp (-a * ‖realProdToComplex p - c‖ ^ 2) =
          Real.exp (-a * (p.1 - c.re) ^ 2) * Real.exp (-a * (p.2 - c.im) ^ 2) := by
        rw [← Real.exp_add, ← Complex.normSq_eq_norm_sq]
        simp only [realProdToComplex, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im]
        congr 1; ring
      have hst : star (realProdToComplex p - c) =
          ((p.1 - c.re : ℝ) : ℂ) - Complex.I * ((p.2 - c.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [realProdToComplex]; ring
      simp only [Pi.add_apply, Complex.ofRealCLM_apply, hexp, hst]
      push_cast; ring
    have hf₂_int : Integrable (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) • f₂ (realProdToComplex p)) (volume.prod volume) := by
      have hcomb := ((hterm1_int.const_mul ((w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ))).add
        (hterm2_int.const_mul (z₁ * (σ : ℂ)))).const_mul (Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℂ)
      refine hcomb.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply]
      rw [← norm_sq_realProdToComplex p, hrew (realProdToComplex p)]
      ring
    have hf₂_meas : AEStronglyMeasurable f₂ cplxGauss := by
      have hcont : Continuous f₂ := by
        unfold f₂; fun_prop
      exact hcont.aestronglyMeasurable
    change ∫ z₂ : ℂ, f₂ z₂ ∂cplxGauss = _
    rw [integral_cplxGauss f₂ hf₂_meas hf₂_int]
    simp_rw [hrew]
    have hint_part1 : ∀ x : ℝ, Integrable (fun y : ℝ =>
        (w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := by
      intro x
      have hy : Integrable (fun y : ℝ => Real.exp (-a * (y - c.im) ^ 2)) :=
        (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.im
      refine ((Complex.ofRealCLM.integrable_comp hy).const_mul
        ((w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-a * (x - c.re) ^ 2) : ℂ))).congr
        (Filter.Eventually.of_forall fun y => ?_)
      have hexp : Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) =
          Real.exp (-a * (x - c.re) ^ 2) * Real.exp (-a * (y - c.im) ^ 2) := by
        rw [← Real.exp_add, ← Complex.normSq_eq_norm_sq]
        simp only [realProdToComplex, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im]
        congr 1; ring
      simp only [Complex.ofRealCLM_apply, hexp]; push_cast; ring
    have hint_part2 : ∀ x : ℝ, Integrable (fun y : ℝ =>
        z₁ * (σ : ℂ) * star (realProdToComplex (x, y) - c) *
          (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := by
      intro x
      have hy0 : Integrable (fun y : ℝ => Real.exp (-a * (y - c.im) ^ 2)) :=
        (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.im
      have hy1 : Integrable (fun y : ℝ => (y - c.im) * Real.exp (-a * (y - c.im) ^ 2)) :=
        (integrable_mul_exp_neg_mul_sq ha_pos).comp_sub_right c.im
      have hA := (Complex.ofRealCLM.integrable_comp hy0).const_mul
        (z₁ * (σ : ℂ) * ((x - c.re : ℝ) : ℂ) * (Real.exp (-a * (x - c.re) ^ 2) : ℂ))
      have hB := (Complex.ofRealCLM.integrable_comp hy1).const_mul
        (-Complex.I * z₁ * (σ : ℂ) * (Real.exp (-a * (x - c.re) ^ 2) : ℂ))
      refine (hA.add hB).congr (Filter.Eventually.of_forall fun y => ?_)
      have hexp : Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) =
          Real.exp (-a * (x - c.re) ^ 2) * Real.exp (-a * (y - c.im) ^ 2) := by
        rw [← Real.exp_add, ← Complex.normSq_eq_norm_sq]
        simp only [realProdToComplex, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im]
        congr 1; ring
      have hst : star (realProdToComplex (x, y) - c) =
          ((x - c.re : ℝ) : ℂ) - Complex.I * ((y - c.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [realProdToComplex]; ring
      simp only [Pi.add_apply, Complex.ofRealCLM_apply, hexp, hst]; push_cast; ring
    have hsplit_xy :
        ∫ x : ℝ, ∫ y : ℝ,
          (Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℂ) *
            ((w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) +
             z₁ * (σ : ℂ) * star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) =
        (Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℂ) *
          ((w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) * ((Real.pi / a : ℝ) : ℂ) +
           z₁ * (σ : ℂ) * 0) := by
      simp_rw [integral_const_mul]
      congr 1
      have hadd_x : ∀ x : ℝ,
          ∫ y : ℝ,
            ((w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) +
             z₁ * (σ : ℂ) * star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) =
          (w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) *
            (∫ y : ℝ, (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) +
          z₁ * (σ : ℂ) *
            (∫ y : ℝ, star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := by
        intro x
        rw [integral_add (hint_part1 x) (hint_part2 x)]
        have h2' : ∀ y : ℝ, z₁ * (σ : ℂ) * star (realProdToComplex (x, y) - c) *
            (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) =
            (z₁ * (σ : ℂ)) * (star (realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := fun y => by ring
        simp_rw [h2', integral_const_mul]
      simp_rw [hadd_x]
      have hx_int1 : Integrable (fun x : ℝ =>
          (w / (a : ℂ)) * ((‖z₁‖ ^ 2 : ℝ) : ℂ) *
            ∫ y : ℝ, (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) :=
        (hterm1_int.integral_prod_left).const_mul _
      have hx_int2 : Integrable (fun x : ℝ =>
          z₁ * (σ : ℂ) *
            ∫ y : ℝ, star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) :=
        (hterm2_int.integral_prod_left).const_mul _
      rw [integral_add hx_int1 hx_int2, integral_const_mul, integral_const_mul]
      have hI1 : ∫ x : ℝ, ∫ y : ℝ, (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) =
          ((Real.pi / a : ℝ) : ℂ) := by
        have hcomp : ∀ x : ℝ, ∫ y : ℝ, (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) =
            ((∫ y : ℝ, Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℝ) : ℂ) := fun x =>
          integral_complex_ofReal (g := fun y : ℝ => Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2))
        simp_rw [hcomp]
        rw [integral_complex_ofReal (g := fun x : ℝ => ∫ y : ℝ, Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2))]
        rw [integral_complex_exp_shift ha_pos c]
      have hI2 : ∫ x : ℝ, ∫ y : ℝ,
          star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) = 0 := by
        have hconj_eq : ∀ x y : ℝ,
            star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ) =
            Complex.conjCLE ((realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := fun x y => by
          simp only [Complex.star_def, Complex.conjCLE_apply, map_mul, Complex.conj_ofReal]
        simp_rw [hconj_eq]
        have hy_int : ∀ x : ℝ, Integrable (fun y : ℝ =>
            (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := by
          intro x
          have h1 : Integrable (fun y : ℝ =>
              star (realProdToComplex (x, y) - c) * (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := by
            have hy0 : Integrable (fun y : ℝ => Real.exp (-a * (y - c.im) ^ 2)) :=
              (integrable_exp_neg_mul_sq ha_pos).comp_sub_right c.im
            have hy1 : Integrable (fun y : ℝ => (y - c.im) * Real.exp (-a * (y - c.im) ^ 2)) :=
              (integrable_mul_exp_neg_mul_sq ha_pos).comp_sub_right c.im
            have hA := (Complex.ofRealCLM.integrable_comp hy0).const_mul
              (((x - c.re : ℝ) : ℂ) * (Real.exp (-a * (x - c.re) ^ 2) : ℂ))
            have hB := (Complex.ofRealCLM.integrable_comp hy1).const_mul
              (-Complex.I * (Real.exp (-a * (x - c.re) ^ 2) : ℂ))
            refine (hA.add hB).congr (Filter.Eventually.of_forall fun y => ?_)
            have hexp : Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) =
                Real.exp (-a * (x - c.re) ^ 2) * Real.exp (-a * (y - c.im) ^ 2) := by
              rw [← Real.exp_add, ← Complex.normSq_eq_norm_sq]
              simp only [realProdToComplex, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
                Complex.mul_im, Complex.I_re, Complex.I_im]
              congr 1; ring
            have hst : star (realProdToComplex (x, y) - c) =
                ((x - c.re : ℝ) : ℂ) - Complex.I * ((y - c.im : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [realProdToComplex]; ring
            simp only [Pi.add_apply, Complex.ofRealCLM_apply, hexp, hst]; push_cast; ring
          refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp h1).congr
            (Filter.Eventually.of_forall fun y => ?_)
          simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
            Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        have hstep1 : ∀ x : ℝ,
            ∫ y : ℝ, Complex.conjCLE ((realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) =
            Complex.conjCLE (∫ y : ℝ, (realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := fun x =>
          Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hy_int x)
        simp_rw [hstep1]
        have hx_int : Integrable (fun x : ℝ =>
            ∫ y : ℝ, (realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) := by
          have hp : Integrable (fun p : ℝ × ℝ =>
              (realProdToComplex p - c) *
                (Real.exp (-a * ‖realProdToComplex p - c‖ ^ 2) : ℂ)) (volume.prod volume) := by
            refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp hterm2_int).congr
              (Filter.Eventually.of_forall fun p => ?_)
            simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
              Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          exact hp.integral_prod_left
        have hstep2 : ∫ x : ℝ, Complex.conjCLE (∫ y : ℝ, (realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) =
            Complex.conjCLE (∫ x : ℝ, ∫ y : ℝ, (realProdToComplex (x, y) - c) *
              (Real.exp (-a * ‖realProdToComplex (x, y) - c‖ ^ 2) : ℂ)) :=
          Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hx_int
        rw [hstep2, integral_complex_sub_mul_exp_shift ha_pos c, map_zero]
      rw [hI1, hI2]
    rw [hsplit_xy, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    push_cast
    field_simp [hpi, haC]
    ring
  simp_rw [hinner]
  let g₁ : ℂ → ℂ := fun z₁ =>
    (w / ((a ^ 2 : ℝ) : ℂ)) * ((‖z₁‖ ^ 2 * Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖z₁‖ ^ 2) : ℝ) : ℂ)
  have hg₁_int : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) • g₁ (realProdToComplex p)) (volume.prod volume) := by
    have hsq : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-b * t ^ 2)) volume := by
      simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb_pos (by norm_num : (-1 : ℝ) < 2)
    have hex : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb_pos
    have hp := (Complex.ofRealCLM.integrable_comp ((hsq.mul_prod hex).add (hex.mul_prod hsq))).const_mul
      (w / ((a ^ 2 : ℝ) : ℂ))
    refine hp.congr (Filter.Eventually.of_forall fun p => ?_)
    have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖realProdToComplex p‖ ^ 2) =
        Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2) := by
      rw [norm_sq_realProdToComplex, ← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [b]; ring
    simp only [g₁, Pi.add_apply, Complex.real_smul, Complex.ofRealCLM_apply]
    have hns : ‖realProdToComplex p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := norm_sq_realProdToComplex p
    calc (w / ((a ^ 2 : ℝ) : ℂ)) *
          ((((p.1 ^ 2 * Real.exp (-b * p.1 ^ 2)) * Real.exp (-b * p.2 ^ 2) +
            Real.exp (-b * p.1 ^ 2) * (p.2 ^ 2 * Real.exp (-b * p.2 ^ 2)) : ℝ)) : ℂ)
        = (w / ((a ^ 2 : ℝ) : ℂ)) *
          ((((p.1 ^ 2 + p.2 ^ 2) * (Real.exp (-b * p.1 ^ 2) * Real.exp (-b * p.2 ^ 2)) : ℝ)) : ℂ) := by
            push_cast; ring
      _ = (w / ((a ^ 2 : ℝ) : ℂ)) *
          (((‖realProdToComplex p‖ ^ 2 * (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
              Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖realProdToComplex p‖ ^ 2)) : ℝ)) : ℂ) := by
            rw [← hexp, hns]
      _ = _ := by simp only [Complex.ofReal_mul]; ring
  have hg₁_meas : AEStronglyMeasurable g₁ cplxGauss := by
    have hc : Continuous g₁ := by unfold g₁; fun_prop
    exact hc.aestronglyMeasurable
  change ∫ z₁ : ℂ, g₁ z₁ ∂cplxGauss = _
  rw [integral_cplxGauss g₁ hg₁_meas hg₁_int]
  have hrew1 : ∀ x y : ℝ,
      Real.exp (-‖realProdToComplex (x, y)‖ ^ 2) • g₁ (realProdToComplex (x, y)) =
      (w / ((a ^ 2 : ℝ) : ℂ)) *
        ((‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2) : ℝ) : ℂ) := by
    intro x y
    have hexp : Real.exp (-‖realProdToComplex (x, y)‖ ^ 2) *
        Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖realProdToComplex (x, y)‖ ^ 2) =
        Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; simp only [b]; ring
    simp only [g₁, Complex.real_smul]
    calc (Real.exp (-‖realProdToComplex (x, y)‖ ^ 2) : ℂ) *
          ((w / ((a ^ 2 : ℝ) : ℂ)) *
            ((‖realProdToComplex (x, y)‖ ^ 2 *
              Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖realProdToComplex (x, y)‖ ^ 2) : ℝ) : ℂ))
        = (w / ((a ^ 2 : ℝ) : ℂ)) *
          ((‖realProdToComplex (x, y)‖ ^ 2 *
            (Real.exp (-‖realProdToComplex (x, y)‖ ^ 2) *
             Real.exp (-(t₁ + t₂ * ‖w‖ ^ 2 / a) * ‖realProdToComplex (x, y)‖ ^ 2)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = _ := by rw [hexp]
  simp_rw [hrew1, integral_const_mul]
  have hI_real : ∫ x : ℝ, ∫ y : ℝ,
      ((‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2) : ℝ) : ℂ) =
      ((Real.pi / b ^ 2 : ℝ) : ℂ) := by
    have hcomp_y : ∀ x : ℝ,
        ∫ y : ℝ, ((‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2) : ℝ) : ℂ) =
        ((∫ y : ℝ, ‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2) : ℝ) : ℂ) := fun x =>
      integral_complex_ofReal (g := fun y : ℝ => ‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2))
    simp_rw [hcomp_y]
    rw [integral_complex_ofReal (g := fun x : ℝ => ∫ y : ℝ, ‖realProdToComplex (x, y)‖ ^ 2 * Real.exp (-b * ‖realProdToComplex (x, y)‖ ^ 2))]
    rw [integral_complex_norm_sq_mul_exp hb_pos]
  rw [hI_real, Complex.real_smul]
  have hab : a * b = (1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2 := by
    rw [hb_eq]; field_simp [ha_pos.ne']
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  have habC : (a : ℂ) * (b : ℂ) = (((1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hab
  push_cast at habC ⊢
  rw [← habC]
  field_simp [hpi, haC, hbC]

end ComplexGrothendieckUB
