module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import ComplexGrothendieckUB.GrothendieckCore
import ComplexGrothendieckUB.DyadicCoreRat


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

def psiConstRat : ℕ → ℚ
  | 0 => 1 / 2
  | n + 1 => psiConstRat n * ((2 * n + 1 : ℚ) / (2 * (n + 2) : ℚ))

noncomputable def psiConst (n : ℕ) : ℝ := Real.sqrt Real.pi * (psiConstRat n : ℝ)

def haagerupAlphaRat (n : ℕ) : ℚ := ((n + 1 : ℕ) : ℚ) * (psiConstRat n) ^ 2

noncomputable def haagerupAlpha (n : ℕ) : ℝ := Real.pi * (haagerupAlphaRat n : ℝ)

theorem haagerupAlpha_eq (n : ℕ) :
    haagerupAlpha n = ((n + 1 : ℕ) : ℝ) * (psiConst n) ^ 2 := by
  unfold haagerupAlpha haagerupAlphaRat psiConst
  push_cast
  rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

noncomputable def psi0 (t : ℝ) (n : ℕ) : ℝ := t ^ n / (1 + t) ^ (n + 2)

noncomputable def psi1 (t : ℝ) : ℕ → ℝ
  | 0 => 2 / (1 + t) ^ 3
  | n + 1 => (2 * t - ((n + 1 : ℕ) : ℝ)) * t ^ n / (1 + t) ^ (n + 4)

noncomputable def psi2 (t : ℝ) : ℕ → ℝ
  | 0 => 6 / (1 + t) ^ 4
  | 1 => (6 * t - 6) / (1 + t) ^ 5
  | n + 2 =>
      (6 * t ^ 2 - 6 * ((n + 2 : ℕ) : ℝ) * t + ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
        t ^ n / (1 + t) ^ (n + 6)

private lemma hasDerivAt_one_add_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ k) ((k : ℝ) * (1 + t) ^ (k - 1) * (0 + 1)) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).pow k
  change HasDerivAt (fun x : ℝ => (1 + x) ^ k) _ t at h
  exact h

theorem hasDerivAt_psi0 {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun x => psi0 x n) (-psi1 t n) t := by
  have h1 : 1 + t ≠ 0 := by linarith
  unfold psi0
  cases n with
  | zero =>
    simp only [pow_zero, zero_add, psi1]
    have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) / (1 + x) ^ 2)
        ((0 * (1 + t) ^ 2 - 1 * (((2 : ℕ) : ℝ) * (1 + t) ^ (2 - 1) * (0 + 1))) / ((1 + t) ^ 2) ^ 2) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_one_add_pow 2 t) (pow_ne_zero 2 h1)
      change HasDerivAt (fun x : ℝ => (1 : ℝ) / (1 + x) ^ 2) _ t at h
      exact h
    convert hd using 1
    push_cast
    field_simp [h1]
    ring
  | succ m =>
    simp only [psi1]
    have hd : HasDerivAt (fun x : ℝ => x ^ (m + 1) / (1 + x) ^ (m + 1 + 2))
        ((((m + 1 : ℕ) : ℝ) * t ^ (m + 1 - 1) * (1 + t) ^ (m + 1 + 2) -
          t ^ (m + 1) * (((m + 1 + 2 : ℕ) : ℝ) * (1 + t) ^ (m + 1 + 2 - 1) * (0 + 1))) /
          ((1 + t) ^ (m + 1 + 2)) ^ 2) t := by
      have h := (hasDerivAt_pow (m + 1) t).div (hasDerivAt_one_add_pow (m + 1 + 2) t)
        (pow_ne_zero (m + 1 + 2) h1)
      change HasDerivAt (fun x : ℝ => x ^ (m + 1) / (1 + x) ^ (m + 1 + 2)) _ t at h
      exact h
    convert hd using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    have hpow2 : (1 + t) ^ (m + 2) ≠ 0 := pow_ne_zero _ h1
    have hpow3 : (1 + t) ^ (m + 3) ≠ 0 := pow_ne_zero _ h1
    have hpow4 : (1 + t) ^ (m + 4) ≠ 0 := pow_ne_zero _ h1
    field_simp [h1, hpow2, hpow3, hpow4]
    ring

theorem hasDerivAt_psi1 {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun x => psi1 x n) (-psi2 t n) t := by
  have h1 : 1 + t ≠ 0 := by linarith
  cases n with
  | zero =>
    simp only [psi1, psi2]
    have hd : HasDerivAt (fun x : ℝ => (2 : ℝ) / (1 + x) ^ 3)
        ((0 * (1 + t) ^ 3 - 2 * (((3 : ℕ) : ℝ) * (1 + t) ^ (3 - 1) * (0 + 1))) / ((1 + t) ^ 3) ^ 2) t := by
      have h := (hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_one_add_pow 3 t) (pow_ne_zero 3 h1)
      change HasDerivAt (fun x : ℝ => (2 : ℝ) / (1 + x) ^ 3) _ t at h
      exact h
    convert hd using 1
    push_cast
    field_simp [h1]
    ring
  | succ m =>
    cases m with
    | zero =>
      simp only [psi1, psi2, pow_zero, mul_one, zero_add]
      have hd : HasDerivAt (fun x : ℝ => (2 * x - ((1 : ℕ) : ℝ)) / (1 + x) ^ 4)
          (((2 * 1 - 0) * (1 + t) ^ 4 -
            (2 * t - ((1 : ℕ) : ℝ)) * (((4 : ℕ) : ℝ) * (1 + t) ^ (4 - 1) * (0 + 1))) / ((1 + t) ^ 4) ^ 2) t := by
        have h := (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t ((1 : ℕ) : ℝ))).div
          (hasDerivAt_one_add_pow 4 t) (pow_ne_zero 4 h1)
        change HasDerivAt (fun x : ℝ => (2 * x - ((1 : ℕ) : ℝ)) / (1 + x) ^ 4) _ t at h
        exact h
      convert hd using 1
      push_cast
      field_simp [h1]
      ring
    | succ k =>
      simp only [psi1, psi2]
      have hnum : HasDerivAt (fun x : ℝ => (2 * x - ((k + 2 : ℕ) : ℝ)) * x ^ (k + 1))
          ((2 * 1 - 0) * t ^ (k + 1) +
            (2 * t - ((k + 2 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1))) t := by
        have h := (((hasDerivAt_id t).const_mul 2).sub
          (hasDerivAt_const t ((k + 2 : ℕ) : ℝ))).mul (hasDerivAt_pow (k + 1) t)
        change HasDerivAt (fun x : ℝ => (2 * x - ((k + 2 : ℕ) : ℝ)) * x ^ (k + 1)) _ t at h
        exact h
      have hd := hnum.div (hasDerivAt_one_add_pow (k + 1 + 4) t) (pow_ne_zero (k + 1 + 4) h1)
      change HasDerivAt (fun x : ℝ => (2 * x - ((k + 2 : ℕ) : ℝ)) * x ^ (k + 1) / (1 + x) ^ (k + 1 + 4)) _ t at hd
      convert hd using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      have hp4 : (1 + t) ^ (k + 4) ≠ 0 := pow_ne_zero _ h1
      have hp5 : (1 + t) ^ (k + 5) ≠ 0 := pow_ne_zero _ h1
      have hp6 : (1 + t) ^ (k + 6) ≠ 0 := pow_ne_zero _ h1
      field_simp [h1, hp4, hp5, hp6]
      ring

theorem tsum_nat_succ_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) = (1 - x)⁻¹ ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have h1 : HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h3 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * x ^ n) (x / (1 - x) ^ 2 + (1 - x)⁻¹) := by
    convert h2.add h1 using 1
    ext n; push_cast; ring
  have hne : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  rw [h3.tsum_eq]
  field_simp [hne]
  ring

theorem kernel_series_psi0 {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    w / ((((1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2 : ℝ) ^ 2 : ℝ) : ℂ) =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psi0 t₁ n * psi0 t₂ n) : ℝ) : ℂ) *
        (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  have h1 : 0 < 1 + t₁ := by linarith
  have h2 : 0 < 1 + t₂ := by linarith
  let r : ℝ := (t₁ / (1 + t₁)) * (t₂ / (1 + t₂)) * ‖w‖ ^ 2
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    have hlt1 : t₁ / (1 + t₁) < 1 := (div_lt_one h1).mpr (by linarith)
    have hlt2 : t₂ / (1 + t₂) < 1 := (div_lt_one h2).mpr (by linarith)
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hp1 : 0 ≤ t₁ / (1 + t₁) := by positivity
    have hp2 : 0 ≤ t₂ / (1 + t₂) := by positivity
    have hm12 : (t₁ / (1 + t₁)) * (t₂ / (1 + t₂)) < 1 := by nlinarith
    have hm12_nn : 0 ≤ (t₁ / (1 + t₁)) * (t₂ / (1 + t₂)) := mul_nonneg hp1 hp2
    have hle : r ≤ (t₁ / (1 + t₁)) * (t₂ / (1 + t₂)) * 1 :=
      mul_le_mul_of_nonneg_left hw2 hm12_nn
    linarith
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr_nonneg]
  have htsum := tsum_nat_succ_mul_pow hr_abs
  have hterm : ∀ n : ℕ,
      (((((n + 1 : ℕ) : ℝ) * psi0 t₁ n * psi0 t₂ n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))) =
      (w / ((((1 + t₁) ^ 2 * (1 + t₂) ^ 2 : ℝ)) : ℂ)) *
        (((((n + 1 : ℕ) : ℝ) * r ^ n) : ℝ) : ℂ) := by
    intro n
    have hreal : ((n + 1 : ℕ) : ℝ) * psi0 t₁ n * psi0 t₂ n * ‖w‖ ^ (2 * n) =
        (1 / ((1 + t₁) ^ 2 * (1 + t₂) ^ 2)) * (((n + 1 : ℕ) : ℝ) * r ^ n) := by
      unfold psi0
      simp only [r, mul_pow, div_pow, pow_add, pow_mul]
      field_simp [h1.ne', h2.ne']
    have hc : (((((n + 1 : ℕ) : ℝ) * psi0 t₁ n * psi0 t₂ n * ‖w‖ ^ (2 * n)) : ℝ) : ℂ) =
        (((1 / ((1 + t₁) ^ 2 * (1 + t₂) ^ 2) * (((n + 1 : ℕ) : ℝ) * r ^ n)) : ℝ) : ℂ) :=
      congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast] at hc ⊢
    linear_combination w * hc
  simp_rw [hterm, tsum_mul_left, ← Complex.ofReal_tsum, htsum]
  have hfac : ((1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2) =
      (1 + t₁) * (1 + t₂) * (1 - r) := by
    simp only [r]
    field_simp [h1.ne', h2.ne']
  have h1mr : 1 - r ≠ 0 := by linarith
  have hden : (((1 + t₁) * (1 + t₂) - t₁ * t₂ * ‖w‖ ^ 2) ^ 2 : ℝ) =
      ((1 + t₁) ^ 2 * (1 + t₂) ^ 2) * (1 - r) ^ 2 := by
    rw [hfac]; ring
  rw [hden]
  push_cast
  field_simp [h1.ne', h2.ne', h1mr]

noncomputable def realGaussHalf : Measure ℝ :=
  (ENNReal.ofReal (1 / Real.sqrt Real.pi)) •
    volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2)))

theorem realGaussHalf_univ : realGaussHalf Set.univ = 1 := by
  unfold realGaussHalf
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · have hg := integral_gaussian (1 : ℝ)
      exact congrArg ENNReal.ofReal (by simpa using hg)
    · have hg := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      simpa using hg
    · exact Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  rw [hint, ← ENNReal.ofReal_mul (by positivity)]
  have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [one_div_mul_cancel hne, ENNReal.ofReal_one]

instance : IsProbabilityMeasure realGaussHalf := ⟨realGaussHalf_univ⟩

theorem integral_realGauss_exp_mul_sq (a : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) :=
  integral_gaussian a

end ComplexGrothendieckUB
