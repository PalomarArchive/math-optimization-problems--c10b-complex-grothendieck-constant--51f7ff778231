module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import ComplexGrothendieckUB.GaussianKernels
import ComplexGrothendieckUB.RealRhoCert4CovData
import ComplexGrothendieckUB.RealRhoCert7_C0


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology Polynomial

private lemma chebyshev_T_eval_cos : ∀ (k : ℕ) (θ : ℝ),
    (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ)
  | 0, θ => by simp
  | 1, θ => by simp
  | k + 2, θ => by
    have hrec : Polynomial.Chebyshev.T ℝ (k + 2 : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ (k + 1 : ℤ) -
          Polynomial.Chebyshev.T ℝ (k : ℤ) :=
      Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast, hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [← hcast1, chebyshev_T_eval_cos (k + 1) θ, chebyshev_T_eval_cos k θ]
    have h1 : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
    have h2 : ((k : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

theorem re_aeval_real_poly_circle (p : Polynomial ℝ) (R θ : ℝ) :
    (Polynomial.aeval ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) p).re =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * R ^ k * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : (algebraMap ℝ ℂ (p.coeff k) * ((R : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)))).re =
      (p.coeff k * R ^ k) * (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re := by
    have hr : algebraMap ℝ ℂ (p.coeff k) * (R : ℂ) ^ k = ((p.coeff k * R ^ k : ℝ) : ℂ) := by
      simp [Complex.ofReal_pow]
    have he : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [← mul_assoc, hr, he, Complex.re_ofReal_mul]
  rw [h1, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, mul_one, sub_zero, add_zero]
  rw [chebyshev_T_eval_cos]

theorem re_le_closedBall_of_sphere {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f)
    (hsphere : ∀ z : ℂ, ‖z‖ = R → (f z).re ≤ B) :
    ∀ z : ℂ, ‖z‖ ≤ R → (f z).re ≤ B := by
  let g : ℂ → ℂ := fun z => Complex.exp (f z)
  have hg_diff : DiffContOnCl ℂ g (Metric.ball 0 R) :=
    (Complex.differentiable_exp.comp hf).diffContOnCl
  have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖g z‖ ≤ Real.exp B := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hR.ne'] at hz
    have hnz : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    simp only [g, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hsphere z hnz)
  intro z hz
  have hmem : z ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR.ne']
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hle : ‖g z‖ ≤ Real.exp B :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hg_diff hfront hmem
  simp only [g, Complex.norm_exp] at hle
  exact Real.exp_le_exp.mp hle

theorem mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ∈ Complex.slitPlane :=
  Or.inl hw

theorem norm_cpow_neg_half_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hre : δ ≤ w.re) :
    ‖w ^ (-(1 / 2 : ℂ))‖ ≤ (Real.sqrt δ)⁻¹ := by
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0] at hre; simp at hre; linarith
  have hnorm_ge : δ ≤ ‖w‖ := hre.trans (Complex.re_le_norm w)
  have hnorm_pos : 0 < ‖w‖ := hδ.trans_le hnorm_ge
  have hcpow : ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp, Real.rpow_def_of_pos hnorm_pos]
    congr 1
    have hc : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
  rw [hcpow, Real.rpow_neg hnorm_pos.le, ← Real.sqrt_eq_rpow]
  exact inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hnorm_ge)

def centralBinomHalf : ℕ → ℚ
  | 0 => 1
  | n + 1 => centralBinomHalf n * ((2 * n + 1 : ℚ) / (2 * (n + 1) : ℚ))

theorem centralBinomHalf_eq_psiConstRat (n : ℕ) :
    centralBinomHalf n = 2 * ((n + 1 : ℕ) : ℚ) * psiConstRat n := by
  induction n with
  | zero => norm_num [centralBinomHalf, psiConstRat]
  | succ k ih =>
    simp only [centralBinomHalf, psiConstRat, ih]
    push_cast
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hk1, hk2]
    ring

theorem integral_cos_sq_mul_sin_pow (j : ℕ) :
    (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * j)) =
      Real.pi / 2 * (psiConstRat j : ℝ) := by
  have hcongr : (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * j)) =
      (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.sin ψ) ^ (2 * j)) -
      (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.sin ψ) ^ (2 * (j + 1))) := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun ψ _ => ?_
      have hc : (Real.cos ψ) ^ 2 = 1 - (Real.sin ψ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
      rw [hc, sub_mul, one_mul, ← pow_add]
      congr 1; ring
    · exact (Real.continuous_sin.pow _).intervalIntegrable _ _
    · exact (Real.continuous_sin.pow _).intervalIntegrable _ _
  rw [hcongr]
  have hsin : ∀ m : ℕ, (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.sin ψ) ^ (2 * m)) =
      Real.pi / 2 * (centralBinomHalf m : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp [centralBinomHalf]
    | succ k ih =>
      have heq : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [heq]
      have hstep : (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.sin ψ) ^ (2 * k + 2)) =
          ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) *
            (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.sin ψ) ^ (2 * k)) := by
        have haux := integral_sin_pow_aux (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
        simp only [Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, Real.cos_pi_div_two,
          mul_zero, sub_zero, zero_add] at haux
        push_cast at haux
        have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hden]
        linear_combination haux
      rw [hstep, ih]
      simp only [centralBinomHalf, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
      ring
  rw [hsin j, hsin (j + 1)]
  have hrat : (centralBinomHalf j : ℝ) - (centralBinomHalf (j + 1) : ℝ) = (psiConstRat j : ℝ) := by
    have hq : centralBinomHalf j - centralBinomHalf (j + 1) = psiConstRat j := by
      simp only [centralBinomHalf, centralBinomHalf_eq_psiConstRat]
      push_cast
      have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hj]
      ring
    exact_mod_cast hq
  linarith [mul_sub (Real.pi / 2) (centralBinomHalf j : ℝ) (centralBinomHalf (j + 1) : ℝ),
    congrArg (fun x => Real.pi / 2 * x) hrat]

theorem cauchy_geometric_tail_bound {q : ℕ → ℂ} {M_Q r : ℝ} (hr : 1 < r)
    (hbound : ∀ n : ℕ, ‖q n‖ ≤ M_Q / r ^ n) (K : ℕ) :
    Summable (fun k : ℕ => ‖q (K + 1 + k)‖) ∧
      (∑' k : ℕ, ‖q (K + 1 + k)‖) ≤ M_Q / (r ^ K * (r - 1)) := by
  have hr_pos : 0 < r := by linarith
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hgeom : HasSum (fun k : ℕ => (M_Q / r ^ (K + 1)) * (r⁻¹) ^ k)
      ((M_Q / r ^ (K + 1)) * (1 - r⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
  have hle : ∀ k : ℕ, ‖q (K + 1 + k)‖ ≤ (M_Q / r ^ (K + 1)) * (r⁻¹) ^ k := by
    intro k
    calc ‖q (K + 1 + k)‖ ≤ M_Q / r ^ (K + 1 + k) := hbound (K + 1 + k)
      _ = (M_Q / r ^ (K + 1)) * (r⁻¹) ^ k := by
          rw [pow_add, inv_pow]; field_simp [hr_pos.ne']
  have hsum : Summable (fun k : ℕ => ‖q (K + 1 + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom.summable
  refine ⟨hsum, ?_⟩
  have htsum : (∑' k : ℕ, ‖q (K + 1 + k)‖) ≤ (M_Q / r ^ (K + 1)) * (1 - r⁻¹)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact hsum.tsum_le_tsum hle hgeom.summable
  have heq : (M_Q / r ^ (K + 1)) * (1 - r⁻¹)⁻¹ = M_Q / (r ^ K * (r - 1)) := by
    have hrm1 : r - 1 ≠ 0 := by linarith
    have h1mr : 1 - r⁻¹ ≠ 0 := by
      have : 1 - r⁻¹ = (r - 1) / r := by field_simp [hr_pos.ne']
      rw [this]; exact div_ne_zero hrm1 hr_pos.ne'
    rw [pow_succ]
    field_simp [hr_pos.ne', hrm1, h1mr]
  linarith

end ComplexGrothendieckUB
