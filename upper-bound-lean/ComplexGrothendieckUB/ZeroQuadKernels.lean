module

public import ComplexGrothendieckUB.KernelExpansions
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
import ComplexGrothendieckUB.CauchyEstimate


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

noncomputable def zqBasis (p : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  z * (((‖z‖ ^ (2 * p) * Real.exp (-t * ‖z‖ ^ 2) : ℝ)) : ℂ)

noncomputable def psiP : ℕ → ℝ → ℕ → ℝ
  | 0, t, n => psi0 t n
  | 1, t, n => psi1 t n
  | _, t, n => psi2 t n

theorem integrable_cplxGauss_norm_pow (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * k)) cplxGauss := by
  have hc : Continuous (fun z : ℂ => ‖z‖ ^ (2 * k)) := by fun_prop
  have hdens : (realGaussHalf.prod realGaussHalf) =
      (volume.prod volume).withDensity (fun p =>
        ENNReal.ofReal ((1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))) := by
    refine Measure.prod_eq fun s t hs ht => ?_
    unfold realGaussHalf
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      withDensity_apply _ hs, withDensity_apply _ ht, withDensity_apply _ (hs.prod ht)]
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← Measure.prod_restrict s t, ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [neg_add, Real.exp_add]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
    rw [Real.sq_sqrt Real.pi_pos.le]
  have h1d : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ (2 * m) * Real.exp (-1 * x ^ 2)) volume := by
    intro m
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)] : (-1 : ℝ) < ((2 * m : ℕ) : ℝ))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.rpow_natCast]
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (2 : ℝ) ^ k * (p.1 ^ (2 * k) + p.2 ^ (2 * k)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))
      (volume.prod volume) := by
    have hA := (h1d k).mul_prod (h1d 0)
    have hB := (h1d 0).mul_prod (h1d k)
    refine ((hA.add hB).const_mul ((2 : ℝ) ^ k)).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, mul_zero, pow_zero, one_mul, neg_add, Real.exp_add]
    ring
  have hr : Integrable (fun p : ℝ × ℝ =>
      ((1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) * ‖realProdToComplex p‖ ^ (2 * k))
      (volume.prod volume) := by
    have hrc : Continuous (fun p : ℝ × ℝ =>
        ((1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) * ‖realProdToComplex p‖ ^ (2 * k)) := by
      unfold realProdToComplex; fun_prop
    refine (hdom.const_mul (1 / Real.pi)).mono' hrc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have hnn : 0 ≤ (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * ‖realProdToComplex p‖ ^ (2 * k) := by
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hpow_le : (p.1 ^ 2 + p.2 ^ 2) ^ k ≤ (2 : ℝ) ^ k * (p.1 ^ (2 * k) + p.2 ^ (2 * k)) := by
      have hmax : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * max (p.1 ^ 2) (p.2 ^ 2) := by
        linarith [le_max_left (p.1 ^ 2) (p.2 ^ 2), le_max_right (p.1 ^ 2) (p.2 ^ 2)]
      have hm_nn : 0 ≤ max (p.1 ^ 2) (p.2 ^ 2) := le_max_of_le_left (sq_nonneg _)
      have hp1 : (p.1 ^ 2 + p.2 ^ 2) ^ k ≤ (2 * max (p.1 ^ 2) (p.2 ^ 2)) ^ k :=
        pow_le_pow_left₀ (by positivity) hmax k
      rw [mul_pow] at hp1
      have hp2 : (max (p.1 ^ 2) (p.2 ^ 2)) ^ k ≤ p.1 ^ (2 * k) + p.2 ^ (2 * k) := by
        rcases le_total (p.1 ^ 2) (p.2 ^ 2) with h | h
        · rw [max_eq_right h, ← pow_mul]
          linarith [pow_nonneg (sq_nonneg p.1) k, pow_mul p.1 2 k]
        · rw [max_eq_left h, ← pow_mul]
          linarith [pow_nonneg (sq_nonneg p.2) k, pow_mul p.2 2 k]
      exact hp1.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
    have hnorm2k : ‖realProdToComplex p‖ ^ (2 * k) = (p.1 ^ 2 + p.2 ^ 2) ^ k := by
      rw [pow_mul, norm_sq_realProdToComplex]
    rw [hnorm2k]
    have hfac : 0 ≤ (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := by positivity
    calc (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) ^ k
        ≤ (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ((2 : ℝ) ^ k * (p.1 ^ (2 * k) + p.2 ^ (2 * k))) :=
          mul_le_mul_of_nonneg_left hpow_le hfac
      _ = 1 / Real.pi * ((2 : ℝ) ^ k * (p.1 ^ (2 * k) + p.2 ^ (2 * k)) *
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) := by ring
  have hmap : Integrable (fun p : ℝ × ℝ => ‖realProdToComplex p‖ ^ (2 * k))
      (realGaussHalf.prod realGaussHalf) := by
    rw [hdens, integrable_withDensity_iff (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hr.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))]
    ring
  exact (integrable_map_measure hc.aestronglyMeasurable measurable_realProdToComplex.aemeasurable).mpr hmap

theorem integrable_prod_cplxGauss_poly (k : ℕ) :
    Integrable (fun p : ℂ × ℂ => (1 + ‖p.1‖ ^ 2) ^ k * (1 + ‖p.2‖ ^ 2) ^ k)
      (cplxGauss.prod cplxGauss) := by
  have h1 : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ k) cplxGauss := by
    have hdom : Integrable (fun z : ℂ => (2 : ℝ) ^ k * (1 + ‖z‖ ^ (2 * k))) cplxGauss :=
      ((integrable_const (1 : ℝ)).add (integrable_cplxGauss_norm_pow k)).const_mul _
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hmax : 1 + ‖z‖ ^ 2 ≤ 2 * max 1 (‖z‖ ^ 2) := by
      linarith [le_max_left (1 : ℝ) (‖z‖ ^ 2), le_max_right (1 : ℝ) (‖z‖ ^ 2)]
    have hp1 : (1 + ‖z‖ ^ 2) ^ k ≤ (2 * max 1 (‖z‖ ^ 2)) ^ k :=
      pow_le_pow_left₀ (by positivity) hmax k
    rw [mul_pow] at hp1
    have hp2 : (max (1 : ℝ) (‖z‖ ^ 2)) ^ k ≤ 1 + ‖z‖ ^ (2 * k) := by
      rcases le_total (1 : ℝ) (‖z‖ ^ 2) with h | h
      · rw [max_eq_right h, ← pow_mul]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) (2 * k)]
    exact hp1.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
  exact h1.mul_prod h1

theorem swap_bivariate_expect {w : ℂ} (hw : ‖w‖ ≤ 1) (Φ Ψ : ℂ → ℂ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hint1 : Integrable (fun p : ℂ × ℂ =>
      Φ p.1 * star (Ψ (star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2)))
      (cplxGauss.prod cplxGauss))
    (hint2 : Integrable (fun p : ℂ × ℂ =>
      Ψ p.1 * star (Φ (star (star w) * p.1 + (Real.sqrt (1 - ‖star w‖ ^ 2) : ℂ) * p.2)))
      (cplxGauss.prod cplxGauss)) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      Φ z₁ * star (Ψ (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂)) ∂cplxGauss ∂cplxGauss =
    star (∫ z₁ : ℂ, ∫ z₂ : ℂ,
      Ψ z₁ * star (Φ (star (star w) * z₁ + (Real.sqrt (1 - ‖star w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss) := by
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![w, (σ : ℂ)]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]
    nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by
    have h1mw : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, σ, Real.sq_sqrt h1mw]
      ring
    nlinarith [norm_nonneg v]
  have huv : inner ℂ u v = w := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u, v]
  have hvu : inner ℂ v u = star w := by rw [← inner_conj_symm, huv]; rfl
  have hF1 : Measurable (Function.uncurry fun a b : ℂ => Φ a * star (Ψ b)) :=
    (hΦ.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hΨ.comp measurable_snd))
  have hF2 : Measurable (Function.uncurry fun a b : ℂ => Ψ a * star (Φ b)) :=
    (hΨ.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hΦ.comp measurable_snd))
  have h1 := integral_cplxGaussPi_unit_pair (le_refl 2) u v hu hv
    (fun a b => Φ a * star (Ψ b)) hF1 (by simpa only [huv] using hint1)
  have h2 := integral_cplxGaussPi_unit_pair (le_refl 2) v u hv hu
    (fun a b => Ψ a * star (Φ b)) hF2 (by simpa only [hvu] using hint2)
  rw [huv] at h1
  rw [hvu] at h2
  rw [← h1, ← h2]
  have hconj_eq : star (∫ z : EuclideanSpace ℂ (Fin 2), Ψ (inner ℂ v z) * star (Φ (inner ℂ u z)) ∂cplxGaussPi 2) =
      ∫ z : EuclideanSpace ℂ (Fin 2), star (Ψ (inner ℂ v z) * star (Φ (inner ℂ u z))) ∂cplxGaussPi 2 :=
    (Complex.conjCLE.integral_comp_comm
      (φ := fun z : EuclideanSpace ℂ (Fin 2) => Ψ (inner ℂ v z) * star (Φ (inner ℂ u z)))).symm
  rw [hconj_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [star_mul, star_star, mul_comm]

theorem bivariate_unit_exp_kernel {w : ℂ} (hw : ‖w‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      unitSign z₁ * star (zqBasis 0 t (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiConst n * psi0 t n) : ℝ) : ℂ) *
      (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  let Z₂ : ℂ × ℂ → ℂ := fun p => star w * p.1 + (σ : ℂ) * p.2
  let H : ℝ × (ℂ × ℂ) → ℂ := fun q =>
    q.2.1 * star (Z₂ q.2) *
      ((Real.exp (-(q.1 ^ 2) * ‖q.2.1‖ ^ 2 - t * ‖Z₂ q.2‖ ^ 2) : ℝ) : ℂ)
  let ν : Measure (ℂ × ℂ) := cplxGauss.prod cplxGauss
  have hH_cont : Continuous H := by unfold H Z₂; fun_prop
  have hZle : ∀ p : ℂ × ℂ, ‖Z₂ p‖ ≤ ‖p.1‖ + ‖p.2‖ := fun p => by
    have hσ1 : σ ≤ 1 := by
      have h1 : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      calc σ = Real.sqrt (1 - ‖w‖ ^ 2) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    calc ‖star w * p.1 + (σ : ℂ) * p.2‖
        ≤ ‖star w * p.1‖ + ‖(σ : ℂ) * p.2‖ := norm_add_le _ _
      _ = ‖w‖ * ‖p.1‖ + σ * ‖p.2‖ := by
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      _ = ‖p.1‖ + ‖p.2‖ := by ring
  have hinner_norm : ∀ p : ℂ × ℂ,
      ∫⁻ x : ℝ, ‖H (x, p)‖ₑ ≤ ENNReal.ofReal (Real.sqrt Real.pi * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) := by
    intro p
    by_cases hp1 : p.1 = 0
    · have hz : ∀ x : ℝ, ‖H (x, p)‖ₑ = 0 := fun x => by simp [H, hp1]
      simp [hz]
    · have h1 : ∀ x : ℝ, ‖H (x, p)‖ₑ ≤
          ENNReal.ofReal (‖Z₂ p‖) * ENNReal.ofReal (‖p.1‖ * Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2)) := by
        intro x
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [H, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add, neg_mul]
        have hex : Real.exp (-(t * ‖Z₂ p‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht, sq_nonneg (‖Z₂ p‖)])
        calc ‖p.1‖ * ‖Z₂ p‖ * (Real.exp (-(x ^ 2 * ‖p.1‖ ^ 2)) * Real.exp (-(t * ‖Z₂ p‖ ^ 2)))
            ≤ ‖p.1‖ * ‖Z₂ p‖ * (Real.exp (-(x ^ 2 * ‖p.1‖ ^ 2)) * 1) := by
              gcongr
          _ = ‖Z₂ p‖ * (‖p.1‖ * Real.exp (-(x ^ 2 * ‖p.1‖ ^ 2))) := by ring
      have hlin : ∫⁻ x : ℝ, ENNReal.ofReal (‖p.1‖ * Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2)) =
          ENNReal.ofReal (Real.sqrt Real.pi) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [integral_const_mul, integral_exp_sq_mul_norm_sq p.1,
            mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hp1)]
        · have hint := (integrable_exp_neg_mul_sq (pow_pos (norm_pos_iff.mpr hp1) 2)).const_mul ‖p.1‖
          refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [show -(‖p.1‖ ^ 2) * x ^ 2 = -(x ^ 2) * ‖p.1‖ ^ 2 by ring]
        · exact Filter.Eventually.of_forall fun x => by positivity
      calc ∫⁻ x : ℝ, ‖H (x, p)‖ₑ
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal (‖Z₂ p‖) * ENNReal.ofReal (‖p.1‖ * Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2)) :=
            lintegral_mono h1
        _ = ENNReal.ofReal (‖Z₂ p‖) * ∫⁻ x : ℝ, ENNReal.ofReal (‖p.1‖ * Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2)) :=
            lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (Real.sqrt Real.pi * ‖Z₂ p‖) := by
            rw [hlin, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
        _ ≤ ENNReal.ofReal (Real.sqrt Real.pi * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hbound : ‖Z₂ p‖ ≤ (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by
              have h1' : 2 * ‖p.1‖ ≤ 1 + ‖p.1‖ ^ 2 := by nlinarith [sq_nonneg (‖p.1‖ - 1)]
              have h2' : 2 * ‖p.2‖ ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - 1)]
              have hprod_nn : 0 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by positivity
              nlinarith [hZle p, sq_nonneg (‖p.1‖), sq_nonneg (‖p.2‖)]
            nlinarith [Real.sqrt_nonneg Real.pi]
  have hH_int : Integrable H (volume.prod ν) := by
    refine ⟨hH_cont.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hH_cont.aestronglyMeasurable.eNorm]
    have hpoly := (integrable_prod_cplxGauss_poly 1).const_mul (Real.sqrt Real.pi)
    have hlt : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.sqrt Real.pi * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) ∂ν < ⊤ := by
      have heq : (fun p : ℂ × ℂ => ENNReal.ofReal (Real.sqrt Real.pi * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2))) =
          fun p : ℂ × ℂ => ‖Real.sqrt Real.pi * ((1 + ‖p.1‖ ^ 2) ^ 1 * (1 + ‖p.2‖ ^ 2) ^ 1)‖ₑ := by
        ext p
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
        congr 1; ring
      rw [heq]
      exact hpoly.2
    exact (lintegral_mono hinner_norm).trans_lt hlt
  have hfub : ∫ p : ℂ × ℂ, (∫ x : ℝ, H (x, p)) ∂ν = ∫ x : ℝ, (∫ p : ℂ × ℂ, H (x, p) ∂ν) :=
    (integral_prod_symm H hH_int).symm.trans (integral_prod H hH_int)
  have hlhs_ae : ∀ᵐ p : ℂ × ℂ ∂ν,
      unitSign p.1 * star (zqBasis 0 t (Z₂ p)) =
        (((1 / Real.sqrt Real.pi : ℝ)) : ℂ) * ∫ x : ℝ, H (x, p) := by
    filter_upwards [ae_ne_zero_bivariate hw] with p hp
    have hfactor : ∫ x : ℝ, H (x, p) =
        p.1 * star (Z₂ p) * ((Real.exp (-t * ‖Z₂ p‖ ^ 2) : ℝ) : ℂ) *
          ((∫ x : ℝ, Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2) : ℝ) : ℂ) := by
      have hrew : (fun x : ℝ => H (x, p)) = fun x =>
          (p.1 * star (Z₂ p) * ((Real.exp (-t * ‖Z₂ p‖ ^ 2) : ℝ) : ℂ)) *
            ((Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2) : ℝ) : ℂ) := by
        ext x
        simp only [H, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
        ring
      rw [hrew, integral_const_mul, integral_complex_ofReal]
    rw [hfactor, integral_exp_sq_mul_norm_sq p.1]
    have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1 : (‖p.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hp.1
    simp only [unitSign, hp.1, ↓reduceIte, zqBasis, mul_zero, pow_zero, one_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [hsp, h1]
  have hunit_int : Integrable (fun p : ℂ × ℂ => unitSign p.1 * star (zqBasis 0 t (Z₂ p))) ν := by
    have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => unitSign p.1 * star (zqBasis 0 t (Z₂ p))) ν := by
      have hZ : Measurable Z₂ := by unfold Z₂; fun_prop
      have hB : Measurable (zqBasis 0 t) := by unfold zqBasis; fun_prop
      exact ((measurable_unitSign.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hB.comp hZ))).aestronglyMeasurable
    refine (integrable_prod_cplxGauss_poly 1).mono' hm (Filter.Eventually.of_forall fun p => ?_)
    simp only [zqBasis, mul_zero, pow_zero, one_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]
    have hex : Real.exp (-t * ‖Z₂ p‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (‖Z₂ p‖)])
    have h1' : 2 * ‖p.1‖ ≤ 1 + ‖p.1‖ ^ 2 := by nlinarith [sq_nonneg (‖p.1‖ - 1)]
    have h2' : 2 * ‖p.2‖ ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - 1)]
    have hprod_nn : 0 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by positivity
    have hZbd : ‖Z₂ p‖ ≤ (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by
      nlinarith [hZle p, sq_nonneg (‖p.1‖), sq_nonneg (‖p.2‖)]
    calc ‖unitSign p.1‖ * (‖Z₂ p‖ * Real.exp (-t * ‖Z₂ p‖ ^ 2))
        ≤ 1 * (‖Z₂ p‖ * 1) := by
          gcongr
          exact norm_unitSign_le_one p.1
      _ ≤ (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by linarith
  have hlhs_eq : ∫ z₁ : ℂ, ∫ z₂ : ℂ, unitSign z₁ * star (zqBasis 0 t (Z₂ (z₁, z₂))) ∂cplxGauss ∂cplxGauss =
      (((1 / Real.sqrt Real.pi : ℝ)) : ℂ) * ∫ x : ℝ, (∫ p : ℂ × ℂ, H (x, p) ∂ν) := by
    rw [← integral_prod _ hunit_int, integral_congr_ae hlhs_ae, integral_const_mul, hfub]
  have hinner_eval : ∀ x : ℝ,
      ∫ p : ℂ × ℂ, H (x, p) ∂ν =
        ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psi0 (x ^ 2) n * psi0 t n) : ℝ) : ℂ) *
          (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    intro x
    have hker := bivariate_exp_kernel hw (sq_nonneg x) ht
    have hser := kernel_series_psi0 (sq_nonneg x) ht hw
    have hp_int : Integrable (fun p : ℂ × ℂ => H (x, p)) ν := by
      have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => H (x, p)) ν :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      refine ((integrable_prod_cplxGauss_poly 1).const_mul 2).mono' hm (Filter.Eventually.of_forall fun p => ?_)
      simp only [H, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]
      have hs1 : 0 ≤ x ^ 2 * ‖p.1‖ ^ 2 := by positivity
      have hs2 : 0 ≤ t * ‖Z₂ p‖ ^ 2 := by positivity
      have hex : Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2 - t * ‖Z₂ p‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have hprod : ‖p.1‖ * ‖Z₂ p‖ ≤ 2 * ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) := by
        have ham : ‖p.1‖ * ‖p.2‖ ≤ ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
        nlinarith [hZle p, norm_nonneg p.1, sq_nonneg (‖p.1‖), sq_nonneg (‖p.2‖)]
      calc ‖p.1‖ * ‖Z₂ p‖ * Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2 - t * ‖Z₂ p‖ ^ 2)
          ≤ ‖p.1‖ * ‖Z₂ p‖ * 1 := mul_le_mul_of_nonneg_left hex (by positivity)
        _ ≤ 2 * ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) := by linarith
    rw [integral_prod _ hp_int]
    exact hker.trans hser
  rw [hlhs_eq]
  simp_rw [hinner_eval]
  let F : ℕ → ℝ → ℂ := fun n x =>
    (((((n + 1 : ℕ) : ℝ) * psi0 (x ^ 2) n * psi0 t n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    have hc : Continuous (F n) := by
      unfold F psi0
      fun_prop (disch := intro x; exact pow_ne_zero _ (by positivity))
    exact hc.aestronglyMeasurable
  have hpsi0_nn : ∀ n : ℕ, 0 ≤ psi0 t n := fun n => by unfold psi0; positivity
  have hF_lint : ∀ n : ℕ,
      ∫⁻ x : ℝ, ‖F n x‖ₑ =
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (Real.pi * (psiConstRat n : ℝ)) * psi0 t n * (‖w‖ * ‖w‖ ^ (2 * n))) := by
    intro n
    have hterm : ∀ x : ℝ, ‖F n x‖ₑ =
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * psi0 t n * (‖w‖ * ‖w‖ ^ (2 * n))) *
          ENNReal.ofReal (psi0 (x ^ 2) n) := fun x => by
      have hnn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * psi0 (x ^ 2) n * psi0 t n :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by unfold psi0; positivity)) (hpsi0_nn n)
      rw [← ENNReal.ofReal_mul (by have := hpsi0_nn n; positivity), ← ofReal_norm]
      congr 1
      simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn1, norm_pow,
        Real.norm_of_nonneg (norm_nonneg w)]
      ring
    simp_rw [hterm]
    have hpsi_meas : Measurable (fun x : ℝ => ENNReal.ofReal (psi0 (x ^ 2) n)) := by
      unfold psi0; fun_prop (disch := intro x; exact pow_ne_zero _ (by positivity))
    rw [lintegral_const_mul _ hpsi_meas]
    have hpsi_lin : ∫⁻ x : ℝ, ENNReal.ofReal (psi0 (x ^ 2) n) =
        ENNReal.ofReal (Real.pi * (psiConstRat n : ℝ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal, integral_psi0_sq_eq]
      · have hcont : Continuous (fun x : ℝ => psi0 (x ^ 2) n) := by
          unfold psi0
          exact (continuous_pow 2 |>.pow n).div
            ((continuous_const.add (continuous_pow 2)).pow _) fun x => pow_ne_zero _ (by positivity)
        refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (by unfold psi0; positivity)]
        unfold psi0
        have hpos : 0 < 1 + x ^ 2 := by positivity
        have h1 : (x ^ 2) ^ n ≤ (1 + x ^ 2) ^ n := pow_le_pow_left₀ (sq_nonneg x) (by linarith) n
        rw [div_le_iff₀ (pow_pos hpos _), pow_add]
        have h3 : (1 + x ^ 2)⁻¹ * ((1 + x ^ 2) ^ n * (1 + x ^ 2) ^ 2) =
            (1 + x ^ 2) ^ n * (1 + x ^ 2) := by field_simp [hpos.ne']
        rw [h3]; nlinarith [pow_nonneg hpos.le n, sq_nonneg x]
      · exact Filter.Eventually.of_forall fun x => by unfold psi0; positivity
    have hpsiRat_nn : 0 ≤ (psiConstRat n : ℝ) := Rat.cast_nonneg.mpr (psiConstRat_nonneg n)
    rw [hpsi_lin, ← ENNReal.ofReal_mul (by have := hpsi0_nn n; positivity)]
    congr 1; ring
  have hF_sum : ∑' n : ℕ, ∫⁻ x : ℝ, ‖F n x‖ₑ ≠ ⊤ := by
    simp_rw [hF_lint]
    have hr_lt : t / (1 + t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hr_nn : 0 ≤ t / (1 + t) := by positivity
    have hgeom : Summable (fun n : ℕ => Real.pi * ((n + 1 : ℕ) : ℝ) * (t / (1 + t)) ^ n) := by
      have h1 := hasSum_geometric_of_lt_one hr_nn hr_lt
      have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hr_nn])
      exact ((h2.summable.add h1.summable).mul_left Real.pi).congr fun n => by push_cast; ring
    have hbd : ∀ n : ℕ,
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (Real.pi * (psiConstRat n : ℝ)) * psi0 t n * (‖w‖ * ‖w‖ ^ (2 * n))) ≤
          ENNReal.ofReal (Real.pi * ((n + 1 : ℕ) : ℝ) * (t / (1 + t)) ^ n) := fun n => by
      refine ENNReal.ofReal_le_ofReal ?_
      have hpsiRat_le : (psiConstRat n : ℝ) ≤ 1 := by
        have hq : psiConstRat n ≤ 1 := by
          induction n with
          | zero => norm_num [psiConstRat]
          | succ k ih =>
            rw [psiConstRat]
            have hfrac : ((2 * (k : ℚ) + 1) / (2 * ((k : ℚ) + 2))) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            calc psiConstRat k * ((2 * (k : ℚ) + 1) / (2 * ((k : ℚ) + 2)))
                ≤ psiConstRat k * 1 := mul_le_mul_of_nonneg_left hfrac (psiConstRat_nonneg k)
              _ ≤ 1 := by linarith
        exact_mod_cast hq
      have hpsi0_le : psi0 t n ≤ (t / (1 + t)) ^ n := by
        unfold psi0
        rw [div_pow, pow_add]
        have h1 : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
        have hpos : 0 < (1 + t) ^ n := pow_pos (by linarith) n
        have htn : 0 ≤ t ^ n * (1 + t) ^ n := mul_nonneg (pow_nonneg ht n) hpos.le
        rw [div_le_div_iff₀ (mul_pos hpos (by positivity)) hpos]
        nlinarith
      have hw1 : ‖w‖ * ‖w‖ ^ (2 * n) ≤ 1 := by
        have hp := pow_le_one₀ (norm_nonneg w) hw (n := 2 * n)
        nlinarith [norm_nonneg w]
      have hpsiRat_nn : 0 ≤ (psiConstRat n : ℝ) := Rat.cast_nonneg.mpr (psiConstRat_nonneg n)
      calc ((n + 1 : ℕ) : ℝ) * (Real.pi * (psiConstRat n : ℝ)) * psi0 t n * (‖w‖ * ‖w‖ ^ (2 * n))
          ≤ ((n + 1 : ℕ) : ℝ) * (Real.pi * 1) * (t / (1 + t)) ^ n * 1 := by
            gcongr
            exact hpsi0_nn n
        _ = Real.pi * ((n + 1 : ℕ) : ℝ) * (t / (1 + t)) ^ n := by ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbd)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hF_meas hF_sum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hInt_n : ∫ x : ℝ, F n x =
      (((((n + 1 : ℕ) : ℝ) * (Real.pi * (psiConstRat n : ℝ)) * psi0 t n) : ℝ) : ℂ) *
        (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    have hrew : (fun x : ℝ => F n x) = fun x =>
        (((((n + 1 : ℕ) : ℝ) * psi0 t n : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) *
          ((psi0 (x ^ 2) n : ℝ) : ℂ) := by
      ext x; simp only [F]; push_cast; ring
    rw [hrew, integral_const_mul, integral_complex_ofReal, integral_psi0_sq_eq]
    push_cast; ring
  rw [hInt_n, psiConst]
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp [hsp]
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [show (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) ^ 2 from hsq.symm]

end ComplexGrothendieckUB
