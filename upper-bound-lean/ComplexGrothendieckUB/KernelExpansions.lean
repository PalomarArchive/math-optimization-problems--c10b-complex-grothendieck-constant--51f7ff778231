module

public import ComplexGrothendieckUB.UnitaryReduction
public import ComplexGrothendieckUB.CauchyTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

noncomputable def unitSign (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / (‖z‖ : ℂ)

lemma norm_unitSign_le_one (z : ℂ) : ‖unitSign z‖ ≤ 1 := by
  unfold unitSign
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

lemma measurable_unitSign : Measurable unitSign := by
  unfold unitSign
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)

lemma psiConstRat_nonneg : ∀ n : ℕ, 0 ≤ psiConstRat n
  | 0 => by norm_num [psiConstRat]
  | k + 1 => by
    rw [psiConstRat]
    exact mul_nonneg (psiConstRat_nonneg k) (div_nonneg (by positivity) (by positivity))

theorem haagerupAlphaRat_le : ∀ n : ℕ,
    haagerupAlphaRat n ≤ 1 / (2 * ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ))
  | 0 => by norm_num [haagerupAlphaRat, psiConstRat]
  | n + 1 => by
    have ih := haagerupAlphaRat_le n
    have hstep : haagerupAlphaRat (n + 1) =
        haagerupAlphaRat n *
          (((2 * (n : ℚ) + 1) ^ 2) / (4 * ((n : ℚ) + 1) * ((n : ℚ) + 2))) := by
      simp only [haagerupAlphaRat]
      rw [psiConstRat]
      push_cast
      have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    have hratio : ((2 * (n : ℚ) + 1) ^ 2) / (4 * ((n : ℚ) + 1) * ((n : ℚ) + 2)) ≤
        ((n : ℚ) + 1) / ((n : ℚ) + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnn : 0 ≤ haagerupAlphaRat n := by unfold haagerupAlphaRat; positivity
    have hr_nn : 0 ≤ ((n : ℚ) + 1) / ((n : ℚ) + 3) := by positivity
    calc haagerupAlphaRat (n + 1)
        = haagerupAlphaRat n * (((2 * (n : ℚ) + 1) ^ 2) / (4 * ((n : ℚ) + 1) * ((n : ℚ) + 2))) := hstep
      _ ≤ haagerupAlphaRat n * (((n : ℚ) + 1) / ((n : ℚ) + 3)) :=
          mul_le_mul_of_nonneg_left hratio hnn
      _ ≤ (1 / (2 * ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ))) * (((n : ℚ) + 1) / ((n : ℚ) + 3)) :=
          mul_le_mul_of_nonneg_right ih hr_nn
      _ = 1 / (2 * ((n + 1 + 1 : ℕ) : ℚ) * ((n + 1 + 2 : ℕ) : ℚ)) := by
          push_cast
          have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
          have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
          have h3 : ((n : ℚ) + 3) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
          ring

theorem haagerupAlpha_nonneg (n : ℕ) : 0 ≤ haagerupAlpha n := by
  rw [haagerupAlpha_eq]
  positivity

theorem summable_haagerupAlpha : Summable haagerupAlpha := by
  have htel : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    have hlim : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ,
            ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) =
              1 - 1 / ((N : ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0
      · intro n
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
        linarith [one_div_le_one_div_of_le h1 h2]
    refine hlim.summable.congr fun n => ?_
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  refine Summable.of_nonneg_of_le haagerupAlpha_nonneg (fun n => ?_) (htel.mul_left (Real.pi / 2))
  unfold haagerupAlpha
  have hq : (haagerupAlphaRat n : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have h : ((haagerupAlphaRat n : ℚ) : ℝ) ≤ ((1 / (2 * ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (haagerupAlphaRat_le n)
    push_cast at h
    exact h
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  calc Real.pi * (haagerupAlphaRat n : ℝ)
      ≤ Real.pi * (1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hq Real.pi_pos.le
    _ = Real.pi / 2 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        field_simp [h1, h2]

theorem integral_psi0_sq_eq (n : ℕ) :
    (∫ x : ℝ, psi0 (x ^ 2) n) = Real.pi * (psiConstRat n : ℝ) := by
  have hpsi_nonneg : ∀ x : ℝ, 0 ≤ psi0 (x ^ 2) n := fun x => by
    unfold psi0; positivity
  have hpsi_le : ∀ x : ℝ, psi0 (x ^ 2) n ≤ (1 + x ^ 2)⁻¹ := fun x => by
    unfold psi0
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have h1 : (x ^ 2) ^ n ≤ (1 + x ^ 2) ^ n := pow_le_pow_left₀ (sq_nonneg x) (by linarith) n
    have h2 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    rw [div_le_iff₀ (pow_pos hpos _), pow_add]
    have h3 : (1 + x ^ 2)⁻¹ * ((1 + x ^ 2) ^ n * (1 + x ^ 2) ^ 2) =
        (1 + x ^ 2) ^ n * (1 + x ^ 2) := by
      field_simp [hpos.ne']
    rw [h3]
    nlinarith [pow_nonneg hpos.le n]
  have hpsi_cont : Continuous (fun x : ℝ => psi0 (x ^ 2) n) := by
    unfold psi0
    refine (continuous_pow 2 |>.pow n).div ?_ fun x => pow_ne_zero _ (by positivity)
    exact (continuous_const.add (continuous_pow 2)).pow _
  have hpsi_int : Integrable (fun x : ℝ => psi0 (x ^ 2) n) volume :=
    integrable_inv_one_add_sq.mono' hpsi_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hpsi_nonneg x)]
        exact hpsi_le x)
  have htan_sub : ∀ b : ℝ, 0 ≤ b → b < Real.pi / 2 →
      (∫ x in (0 : ℝ)..(Real.tan b), psi0 (x ^ 2) n) =
        ∫ ψ in (0 : ℝ)..b, (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * n) := by
    intro b hb0 hbp
    have hcos_pos : ∀ ψ ∈ Set.uIcc (0 : ℝ) b, 0 < Real.cos ψ := by
      intro ψ hψ
      rw [Set.uIcc_of_le hb0] at hψ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hψ.1], by linarith [hψ.2]⟩
    have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt Real.tan (1 / Real.cos ψ ^ 2) ψ := fun ψ hψ =>
      Real.hasDerivAt_tan (hcos_pos ψ hψ).ne'
    have hcont' : ContinuousOn (fun ψ : ℝ => 1 / Real.cos ψ ^ 2) (Set.uIcc 0 b) :=
      continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
        (fun ψ hψ => pow_ne_zero 2 (hcos_pos ψ hψ).ne')
    have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont' hpsi_cont.continuousOn
    rw [Real.tan_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun ψ hψ => ?_
    have hne : Real.cos ψ ≠ 0 := (hcos_pos ψ hψ).ne'
    dsimp only [Function.comp_apply]
    unfold psi0
    have h1tan : 1 + Real.tan ψ ^ 2 = (Real.cos ψ ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc := Real.sin_sq_add_cos_sq ψ
      field_simp [hne]
      linarith
    rw [h1tan, Real.tan_eq_sin_div_cos, div_pow, inv_pow, div_inv_eq_mul, pow_add,
      div_pow, ← pow_mul, ← pow_mul]
    field_simp [hne]
  have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos_zero : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
      · have hIoo : Set.Ioo 0 (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
          Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
        filter_upwards [hIoo] with ψ hψ
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩
    have hinv : Tendsto (fun ψ => (Real.cos ψ)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hcos_zero
    have hmul := Tendsto.pos_mul_atTop zero_lt_one hsin hinv
    refine hmul.congr fun ψ => ?_
    rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have hlhs_lim : Tendsto (fun b => ∫ x in (0 : ℝ)..(Real.tan b), psi0 (x ^ 2) n)
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ x in Set.Ioi (0 : ℝ), psi0 (x ^ 2) n)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hpsi_int.integrableOn htan_top
  have hrhs_lim : Tendsto (fun b => ∫ ψ in (0 : ℝ)..b, (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * n))
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * n))) := by
    have hcont : Continuous (fun b : ℝ => ∫ ψ in (0 : ℝ)..b, (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * n)) :=
      intervalIntegral.continuous_primitive (fun a b =>
        ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow _)).intervalIntegrable a b) 0
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have heq_ev : (fun b => ∫ x in (0 : ℝ)..(Real.tan b), psi0 (x ^ 2) n) =ᶠ[𝓝[<] (Real.pi / 2)]
      (fun b => ∫ ψ in (0 : ℝ)..b, (Real.cos ψ) ^ 2 * (Real.sin ψ) ^ (2 * n)) := by
    have hIoo : Set.Ioo 0 (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
      Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hIoo] with b hb
    exact htan_sub b hb.1.le hb.2
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), psi0 (x ^ 2) n) = Real.pi / 2 * (psiConstRat n : ℝ) := by
    have huniq := tendsto_nhds_unique (hlhs_lim.congr' heq_ev) hrhs_lim
    rw [huniq, integral_cos_sq_mul_sin_pow]
  have hsplit : (∫ x : ℝ, psi0 (x ^ 2) n) =
      (∫ x in Set.Iic (0 : ℝ), psi0 (x ^ 2) n) + (∫ x in Set.Ioi (0 : ℝ), psi0 (x ^ 2) n) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hpsi_int.integrableOn hpsi_int.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
  have hIic : (∫ x in Set.Iic (0 : ℝ), psi0 (x ^ 2) n) = ∫ x in Set.Ioi (0 : ℝ), psi0 (x ^ 2) n := by
    have h1 : (∫ x in Set.Iic (0 : ℝ), psi0 (x ^ 2) n) = ∫ x in Set.Ici (0 : ℝ), psi0 (x ^ 2) n := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : 0 ≤ x
      · have hnx : -x ≤ 0 := by linarith
        simp [Set.indicator, hx, hnx]
      · have hnx : ¬(-x ≤ 0) := by linarith
        simp [Set.indicator, hx, hnx]
    rw [h1]
    exact integral_Ici_eq_integral_Ioi
  rw [hsplit, hIic, hIoi]
  ring

theorem integral_psi0_sq (n : ℕ) :
    (1 / Real.sqrt Real.pi) * (∫ x : ℝ, psi0 (x ^ 2) n) = psiConst n := by
  rw [integral_psi0_sq_eq, psiConst]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsp]
  rw [Real.sq_sqrt Real.pi_pos.le]

lemma cplxGauss_singleton (c : ℂ) : cplxGauss {c} = 0 := by
  rw [cplxGauss, Measure.map_apply measurable_realProdToComplex (measurableSet_singleton c)]
  have hpre : realProdToComplex ⁻¹' {c} = {(c.re, c.im)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, realProdToComplex]
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      exact ⟨hre, him⟩
    · rintro ⟨rfl, rfl⟩
      exact (Complex.re_add_im c)
  rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod]
  have hrg0 : ∀ a : ℝ, realGaussHalf {a} = 0 := fun a => by
    unfold realGaussHalf
    rw [smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton a),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure, mul_zero]
  rw [hrg0 c.re, zero_mul]

lemma ae_ne_zero_bivariate {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∀ᵐ p : ℂ × ℂ ∂(cplxGauss.prod cplxGauss),
      p.1 ≠ 0 ∧ star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2 ≠ 0 := by
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have h1 : ∀ᵐ p : ℂ × ℂ ∂(cplxGauss.prod cplxGauss), p.1 ≠ 0 := by
    rw [ae_iff]
    have hset : {p : ℂ × ℂ | ¬p.1 ≠ 0} = ({(0 : ℂ)} : Set ℂ) ×ˢ (Set.univ : Set ℂ) := by
      ext p; simp
    rw [hset, Measure.prod_prod, cplxGauss_singleton, zero_mul]
  have h2 : ∀ᵐ p : ℂ × ℂ ∂(cplxGauss.prod cplxGauss), star w * p.1 + (σ : ℂ) * p.2 ≠ 0 := by
    by_cases hσ : σ = 0
    · have hwnorm : ‖w‖ = 1 := by
        have h1mw : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        have hsq : 1 - ‖w‖ ^ 2 = 0 := by
          have := congrArg (· ^ 2) hσ
          simpa [σ, Real.sq_sqrt h1mw] using this
        nlinarith [norm_nonneg w]
      have hsw_ne : star w ≠ 0 := by
        intro h0
        have := congrArg norm h0
        simp [hwnorm] at this
      filter_upwards [h1] with p hp1
      rw [hσ, Complex.ofReal_zero, zero_mul, add_zero]
      exact mul_ne_zero hsw_ne hp1
    · rw [ae_iff]
      have hm : MeasurableSet {p : ℂ × ℂ | ¬star w * p.1 + (σ : ℂ) * p.2 ≠ 0} := by
        have hc : Continuous (fun p : ℂ × ℂ => star w * p.1 + (σ : ℂ) * p.2) := by fun_prop
        have heq : {p : ℂ × ℂ | ¬star w * p.1 + (σ : ℂ) * p.2 ≠ 0} =
            (fun p : ℂ × ℂ => star w * p.1 + (σ : ℂ) * p.2) ⁻¹' {0} := by ext p; simp
        rw [heq]
        exact isClosed_singleton.preimage hc |>.measurableSet
      rw [Measure.prod_apply hm]
      have hsec0 : ∀ z₁ : ℂ,
          cplxGauss (Prod.mk z₁ ⁻¹' {p : ℂ × ℂ | ¬star w * p.1 + (σ : ℂ) * p.2 ≠ 0}) = 0 := by
        intro z₁
        have hsec : Prod.mk z₁ ⁻¹' {p : ℂ × ℂ | ¬star w * p.1 + (σ : ℂ) * p.2 ≠ 0} =
            {-(star w * z₁) / (σ : ℂ)} := by
          ext z₂
          have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
          constructor
          · intro h
            rw [eq_div_iff hσC]
            linear_combination h
          · intro h
            rw [h, mul_div_cancel₀ _ hσC]
            ring
        rw [hsec, cplxGauss_singleton]
      simp_rw [hsec0]
      simp
  exact h1.and h2

lemma integral_exp_sq_mul_norm_sq (z : ℂ) :
    (∫ x : ℝ, Real.exp (-(x ^ 2) * ‖z‖ ^ 2)) = Real.sqrt Real.pi / ‖z‖ := by
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2) * ‖z‖ ^ 2)) =
      fun x : ℝ => Real.exp (-(‖z‖ ^ 2) * x ^ 2) := by
    ext x; congr 1; ring
  rw [heq, integral_gaussian (‖z‖ ^ 2), Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (norm_nonneg z)]

theorem bivariate_unit_kernel {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      unitSign z₁ * star (unitSign (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (haagerupAlpha n : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  let Z₂ : ℂ × ℂ → ℂ := fun p => star w * p.1 + (σ : ℂ) * p.2
  let H : (ℝ × ℝ) × (ℂ × ℂ) → ℂ := fun q =>
    q.2.1 * star (Z₂ q.2) *
      ((Real.exp (-(q.1.1 ^ 2) * ‖q.2.1‖ ^ 2 - (q.1.2 ^ 2) * ‖Z₂ q.2‖ ^ 2) : ℝ) : ℂ)
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let ν : Measure (ℂ × ℂ) := cplxGauss.prod cplxGauss
  have hH_cont : Continuous H := by unfold H Z₂; fun_prop
  have hinner_norm : ∀ p : ℂ × ℂ,
      ∫⁻ xy : ℝ × ℝ, ‖H (xy, p)‖ₑ ∂μ ≤ ENNReal.ofReal Real.pi := by
    intro p
    by_cases hp : p.1 = 0 ∨ Z₂ p = 0
    · have hz : ∀ xy : ℝ × ℝ, ‖H (xy, p)‖ₑ = 0 := fun xy => by
        rcases hp with h | h <;> simp [H, h]
      simp [hz]
    · push Not at hp
      have h1 : ∀ xy : ℝ × ℝ, ‖H (xy, p)‖ₑ =
          ENNReal.ofReal (‖p.1‖ * Real.exp (-(xy.1 ^ 2) * ‖p.1‖ ^ 2)) *
          ENNReal.ofReal (‖Z₂ p‖ * Real.exp (-(xy.2 ^ 2) * ‖Z₂ p‖ ^ 2)) := by
        intro xy
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        congr 1
        simp only [H, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
      simp_rw [h1]
      dsimp only [μ]
      rw [lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (‖p.1‖ * Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2)))
        (g := fun y : ℝ => ENNReal.ofReal (‖Z₂ p‖ * Real.exp (-(y ^ 2) * ‖Z₂ p‖ ^ 2)))
        (by fun_prop) (by fun_prop)]
      have hlin1 : ∀ z : ℂ, z ≠ 0 →
          ∫⁻ x : ℝ, ENNReal.ofReal (‖z‖ * Real.exp (-(x ^ 2) * ‖z‖ ^ 2)) =
            ENNReal.ofReal (Real.sqrt Real.pi) := by
        intro z hz
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [integral_const_mul, integral_exp_sq_mul_norm_sq z,
            mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
        · have hint := (integrable_exp_neg_mul_sq (pow_pos (norm_pos_iff.mpr hz) 2)).const_mul ‖z‖
          refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [show -(‖z‖ ^ 2) * x ^ 2 = -(x ^ 2) * ‖z‖ ^ 2 by ring]
        · exact Filter.Eventually.of_forall fun x => by positivity
      rw [hlin1 p.1 hp.1, hlin1 (Z₂ p) hp.2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        Real.mul_self_sqrt Real.pi_pos.le]
  have hH_int : Integrable H (μ.prod ν) := by
    refine ⟨hH_cont.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hH_cont.aestronglyMeasurable.eNorm]
    calc ∫⁻ p : ℂ × ℂ, ∫⁻ xy : ℝ × ℝ, ‖H (xy, p)‖ₑ ∂μ ∂ν
        ≤ ∫⁻ _ : ℂ × ℂ, ENNReal.ofReal Real.pi ∂ν := lintegral_mono hinner_norm
      _ = ENNReal.ofReal Real.pi := by simp [ν]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfub : ∫ p : ℂ × ℂ, (∫ xy : ℝ × ℝ, H (xy, p) ∂μ) ∂ν =
      ∫ xy : ℝ × ℝ, (∫ p : ℂ × ℂ, H (xy, p) ∂ν) ∂μ :=
    (integral_prod_symm H hH_int).symm.trans (integral_prod H hH_int)
  have hlhs_ae : ∀ᵐ p : ℂ × ℂ ∂ν,
      unitSign p.1 * star (unitSign (Z₂ p)) =
        ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ xy : ℝ × ℝ, H (xy, p) ∂μ := by
    filter_upwards [ae_ne_zero_bivariate hw] with p hp
    have hfactor : ∫ xy : ℝ × ℝ, H (xy, p) ∂μ =
        p.1 * star (Z₂ p) *
          (((∫ x : ℝ, Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2)) *
            (∫ y : ℝ, Real.exp (-(y ^ 2) * ‖Z₂ p‖ ^ 2)) : ℝ) : ℂ) := by
      have hrew : (fun xy : ℝ × ℝ => H (xy, p)) = fun xy =>
          (p.1 * star (Z₂ p)) *
            (((Real.exp (-(xy.1 ^ 2) * ‖p.1‖ ^ 2) * Real.exp (-(xy.2 ^ 2) * ‖Z₂ p‖ ^ 2) : ℝ)) : ℂ) := by
        ext xy
        simp only [H, sub_eq_add_neg, Real.exp_add, neg_mul]
      dsimp only [μ]
      rw [hrew, integral_const_mul, integral_complex_ofReal,
        integral_prod_mul (f := fun x : ℝ => Real.exp (-(x ^ 2) * ‖p.1‖ ^ 2))
          (g := fun y : ℝ => Real.exp (-(y ^ 2) * ‖Z₂ p‖ ^ 2))]
    rw [hfactor, integral_exp_sq_mul_norm_sq p.1, integral_exp_sq_mul_norm_sq (Z₂ p)]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have h1 : (‖p.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hp.1
    have hp2 : Z₂ p ≠ 0 := hp.2
    have h2 : (‖Z₂ p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hp2
    simp only [unitSign, hp.1, hp2, ↓reduceIte, map_div₀, Complex.star_def, Complex.conj_ofReal]
    have hsq : Real.sqrt Real.pi / ‖p.1‖ * (Real.sqrt Real.pi / ‖Z₂ p‖) =
        Real.pi / (‖p.1‖ * ‖Z₂ p‖) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq]
    push_cast
    field_simp [hpi, h1, h2]
  have hunit_int : Integrable (fun p : ℂ × ℂ => unitSign p.1 * star (unitSign (Z₂ p))) ν := by
    have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => unitSign p.1 * star (unitSign (Z₂ p))) ν := by
      have hZ : Measurable Z₂ := by unfold Z₂; fun_prop
      exact ((measurable_unitSign.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (measurable_unitSign.comp hZ))).aestronglyMeasurable
    refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_star]
    nlinarith [norm_unitSign_le_one p.1, norm_unitSign_le_one (Z₂ p),
      norm_nonneg (unitSign p.1), norm_nonneg (unitSign (Z₂ p))]
  have hlhs_eq : ∫ z₁ : ℂ, ∫ z₂ : ℂ, unitSign z₁ * star (unitSign (Z₂ (z₁, z₂))) ∂cplxGauss ∂cplxGauss =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ xy : ℝ × ℝ, (∫ p : ℂ × ℂ, H (xy, p) ∂ν) ∂μ := by
    rw [← integral_prod _ hunit_int, integral_congr_ae hlhs_ae, integral_const_mul, hfub]
  have hinner_eval : ∀ xy : ℝ × ℝ,
      ∫ p : ℂ × ℂ, H (xy, p) ∂ν =
        ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psi0 (xy.1 ^ 2) n * psi0 (xy.2 ^ 2) n) : ℝ) : ℂ) *
          (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    intro xy
    have hker := bivariate_exp_kernel hw (sq_nonneg xy.1) (sq_nonneg xy.2)
    have hser := kernel_series_psi0 (sq_nonneg xy.1) (sq_nonneg xy.2) hw
    have hp_int : Integrable (fun p : ℂ × ℂ => H (xy, p)) ν := by
      have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => H (xy, p)) ν :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hbd : ∀ p : ℂ × ℂ, ‖H (xy, p)‖ ≤ ‖p.1‖ * ‖Z₂ p‖ := fun p => by
        simp only [H, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hsq1 : 0 ≤ xy.1 ^ 2 * ‖p.1‖ ^ 2 := by positivity
        have hsq2 : 0 ≤ xy.2 ^ 2 * ‖Z₂ p‖ ^ 2 := by positivity
        have hex : Real.exp (-(xy.1 ^ 2) * ‖p.1‖ ^ 2 - (xy.2 ^ 2) * ‖Z₂ p‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        exact mul_le_of_le_one_right (by positivity) hex
      have hdom : Integrable (fun p : ℂ × ℂ => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + 1) ν := by
        have h1 : Integrable (fun z : ℂ => ‖z‖ ^ 2) cplxGauss := by
          have hc : Continuous (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
          have hr : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) • ‖realProdToComplex p‖ ^ 2)
              (volume.prod volume) := by
            have hsq : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-1 * t ^ 2)) volume := by
              simpa [Real.rpow_two] using
                integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 2)
            have hex : Integrable (fun t : ℝ => Real.exp (-1 * t ^ 2)) volume :=
              integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
            refine ((hsq.mul_prod hex).add (hex.mul_prod hsq)).congr (Filter.Eventually.of_forall fun p => ?_)
            simp only [Pi.add_apply, smul_eq_mul, norm_sq_realProdToComplex, neg_add, Real.exp_add]
            ring
          have hmap : Integrable (fun p : ℝ × ℝ => ‖realProdToComplex p‖ ^ 2)
              (realGaussHalf.prod realGaussHalf) := by
            have h := (hr.smul (1 / Real.pi))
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
            rw [hdens, integrable_withDensity_iff (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
            refine h.congr (Filter.Eventually.of_forall fun p => ?_)
            simp only [Pi.smul_apply, smul_eq_mul,
              ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))]
            ring
          exact (integrable_map_measure hc.aestronglyMeasurable measurable_realProdToComplex.aemeasurable).mpr hmap
        exact ((h1.comp_fst (μ := cplxGauss) (ν := cplxGauss)).add
          (h1.comp_snd (μ := cplxGauss) (ν := cplxGauss))).add (integrable_const 1)
      refine (hdom.const_mul 2).mono' hm (Filter.Eventually.of_forall fun p => ?_)
      have hZle : ‖Z₂ p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        calc ‖star w * p.1 + (σ : ℂ) * p.2‖
            ≤ ‖star w * p.1‖ + ‖(σ : ℂ) * p.2‖ := norm_add_le _ _
          _ = ‖w‖ * ‖p.1‖ + σ * ‖p.2‖ := by
              rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
              have hσ1 : σ ≤ 1 := by
                have h1 : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
                calc σ = Real.sqrt (1 - ‖w‖ ^ 2) := rfl
                  _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
                  _ = 1 := Real.sqrt_one
              nlinarith [norm_nonneg p.1, norm_nonneg p.2]
          _ = ‖p.1‖ + ‖p.2‖ := by ring
      have hprod : ‖p.1‖ * ‖Z₂ p‖ ≤ ‖p.1‖ ^ 2 + ‖p.1‖ * ‖p.2‖ := by
        nlinarith [norm_nonneg p.1]
      have ham : ‖p.1‖ * ‖p.2‖ ≤ ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
      exact (hbd p).trans (by nlinarith [hprod, ham, norm_nonneg p.1, norm_nonneg p.2])
    rw [integral_prod _ hp_int]
    exact hker.trans hser
  rw [hlhs_eq]
  simp_rw [hinner_eval]
  let F : ℕ → ℝ × ℝ → ℂ := fun n xy =>
    (((((n + 1 : ℕ) : ℝ) * psi0 (xy.1 ^ 2) n * psi0 (xy.2 ^ 2) n) : ℝ) : ℂ) *
      (w * ((‖w‖ : ℂ) ^ (2 * n)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n => by
    have hc : Continuous (F n) := by
      unfold F psi0
      fun_prop (disch := intro xy; exact pow_ne_zero _ (by positivity))
    exact hc.aestronglyMeasurable
  have hF_lint : ∀ n : ℕ,
      ∫⁻ xy : ℝ × ℝ, ‖F n xy‖ₑ ∂μ =
        ENNReal.ofReal (Real.pi * haagerupAlpha n * (‖w‖ * ‖w‖ ^ (2 * n))) := by
    intro n
    have hnn : ∀ xy : ℝ × ℝ, 0 ≤ ((n + 1 : ℕ) : ℝ) * psi0 (xy.1 ^ 2) n * psi0 (xy.2 ^ 2) n := fun xy => by
      unfold psi0; positivity
    have hterm : ∀ xy : ℝ × ℝ, ‖F n xy‖ₑ =
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) * (‖w‖ * ‖w‖ ^ (2 * n))) *
          psi0 (xy.1 ^ 2) n * psi0 (xy.2 ^ 2) n) := fun xy => by
      rw [← ofReal_norm]
      congr 1
      simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn xy), norm_pow,
        Real.norm_of_nonneg (norm_nonneg w)]
      ring
    simp_rw [hterm]
    have hmul : ∀ xy : ℝ × ℝ,
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) * (‖w‖ * ‖w‖ ^ (2 * n))) *
          psi0 (xy.1 ^ 2) n * psi0 (xy.2 ^ 2) n) =
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (‖w‖ * ‖w‖ ^ (2 * n))) *
          (ENNReal.ofReal (psi0 (xy.1 ^ 2) n) * ENNReal.ofReal (psi0 (xy.2 ^ 2) n)) := fun xy => by
      rw [← ENNReal.ofReal_mul (by unfold psi0; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hmul]
    have hpsi_meas : Measurable (fun x : ℝ => ENNReal.ofReal (psi0 (x ^ 2) n)) := by
      unfold psi0
      fun_prop (disch := intro x; exact pow_ne_zero _ (by positivity))
    have hpsi_prod_meas : Measurable (fun xy : ℝ × ℝ =>
        ENNReal.ofReal (psi0 (xy.1 ^ 2) n) * ENNReal.ofReal (psi0 (xy.2 ^ 2) n)) :=
      (hpsi_meas.comp measurable_fst).mul (hpsi_meas.comp measurable_snd)
    rw [lintegral_const_mul _ hpsi_prod_meas]
    dsimp only [μ]
    rw [lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (psi0 (x ^ 2) n))
      (g := fun y : ℝ => ENNReal.ofReal (psi0 (y ^ 2) n))
      hpsi_meas.aemeasurable hpsi_meas.aemeasurable]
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
        rw [h3]
        nlinarith [pow_nonneg hpos.le n, sq_nonneg x]
      · exact Filter.Eventually.of_forall fun x => by unfold psi0; positivity
    have hpsiRat_nn : 0 ≤ (psiConstRat n : ℝ) := Rat.cast_nonneg.mpr (psiConstRat_nonneg n)
    rw [hpsi_lin, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [haagerupAlpha_eq, psiConst]
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hF_sum : ∑' n : ℕ, ∫⁻ xy : ℝ × ℝ, ‖F n xy‖ₑ ∂μ ≠ ⊤ := by
    simp_rw [hF_lint]
    have hbd : ∀ n : ℕ,
        ENNReal.ofReal (Real.pi * haagerupAlpha n * (‖w‖ * ‖w‖ ^ (2 * n))) ≤
          ENNReal.ofReal (Real.pi * haagerupAlpha n) := fun n => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖w‖ * ‖w‖ ^ (2 * n) ≤ 1 := by
        have hp : ‖w‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
        nlinarith [norm_nonneg w]
      exact mul_le_of_le_one_right (mul_nonneg Real.pi_pos.le (haagerupAlpha_nonneg n)) h1
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbd)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg Real.pi_pos.le (haagerupAlpha_nonneg n))
      (summable_haagerupAlpha.mul_left Real.pi)]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hF_meas hF_sum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hInt_n : ∫ xy : ℝ × ℝ, F n xy ∂μ =
      ((Real.pi * haagerupAlpha n : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    have hrew : (fun xy : ℝ × ℝ => F n xy) = fun xy =>
        (((n + 1 : ℕ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) *
          (((psi0 (xy.1 ^ 2) n * psi0 (xy.2 ^ 2) n : ℝ)) : ℂ) := by
      ext xy; simp only [F]; push_cast; ring
    dsimp only [μ]
    rw [hrew, integral_const_mul, integral_complex_ofReal,
      integral_prod_mul (f := fun x : ℝ => psi0 (x ^ 2) n) (g := fun y : ℝ => psi0 (y ^ 2) n),
      integral_psi0_sq_eq]
    rw [haagerupAlpha_eq, psiConst, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    push_cast; ring
  rw [hInt_n]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

lemma embed_unit_vectors_ge_two {m n d : ℕ}
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ (U : Fin m → EuclideanSpace ℂ (Fin (d + 2))) (V : Fin n → EuclideanSpace ℂ (Fin (d + 2))),
      (∀ i, ‖U i‖ = 1) ∧ (∀ j, ‖V j‖ = 1) ∧
      (∀ i j, inner ℂ (U i) (V j) = inner ℂ (u i) (v j)) := by
  let pad : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin (d + 2)) := fun x =>
    WithLp.toLp 2 fun k : Fin (d + 2) =>
      if h : k.val < d then x ⟨k.val, h⟩ else 0
  have hinner : ∀ x y : EuclideanSpace ℂ (Fin d), inner ℂ (pad x) (pad y) = inner ℂ x y := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    rw [Fin.sum_univ_add]
    have hzero : ∑ k : Fin 2, inner ℂ (pad x (Fin.natAdd d k)) (pad y (Fin.natAdd d k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hlt : ¬(d + k.val < d) := by omega
      simp [pad, hlt]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [pad, k.isLt]
  have hnorm : ∀ x : EuclideanSpace ℂ (Fin d), ‖x‖ = 1 → ‖pad x‖ = 1 := by
    intro x hx
    have hi := hinner x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx] at hi
    have hre : ‖pad x‖ ^ 2 = 1 := by
      have h1 : (((‖pad x‖ ^ 2 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by simpa using hi
      exact Complex.ofReal_injective h1
    nlinarith [norm_nonneg (pad x)]
  exact ⟨fun i => pad (u i), fun j => pad (v j),
    fun i => hnorm (u i) (hu i), fun j => hnorm (v j) (hv j),
    fun i j => hinner (u i) (v j)⟩

theorem realRho_branch_bound {m n d K : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : BilinearBound m n A M)
    (ρ : Fin (K + 1) → ℝ) (hρ : ∑ k : Fin (K + 1), |ρ k| ≤ 1)
    (q : ℕ → ℂ)
    (hq_eq : ∀ w : ℂ, ‖w‖ ≤ 1 →
      let wρ := ∑ k : Fin (K + 1), (ρ k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k.val)))
      ∑' j : ℕ, (haagerupAlpha j : ℂ) * (wρ * ((‖wρ‖ : ℂ) ^ (2 * j))) =
        ∑' r : ℕ, q r * (w * ((‖w‖ : ℂ) ^ (2 * r))))
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ‖∑ i : Fin m, ∑ j : Fin n,
      A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M := by
  obtain ⟨D, U0, V0, hU0, hV0, hUV0⟩ := exists_unit_vectors_real_poly_preprocessor ρ hρ u v hu hv
  obtain ⟨U, V, hU, hV, hUV⟩ := embed_unit_vectors_ge_two U0 V0 hU0 hV0
  have hterm : ∀ i j,
      ∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))) =
        ∫ z : EuclideanSpace ℂ (Fin (D + 2)),
          unitSign (inner ℂ (U i) z) * star (unitSign (inner ℂ (V j) z)) ∂cplxGaussPi (D + 2) := by
    intro i j
    have hw_le : ‖inner ℂ (u i) (v j)‖ ≤ 1 := by
      calc ‖inner ℂ (u i) (v j)‖ ≤ ‖u i‖ * ‖v j‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hu i, hv j, mul_one]
    have hW_le : ‖inner ℂ (U i) (V j)‖ ≤ 1 := by
      calc ‖inner ℂ (U i) (V j)‖ ≤ ‖U i‖ * ‖V j‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hU i, hV j, mul_one]
    have hint_prod : Integrable (fun p : ℂ × ℂ =>
        unitSign p.1 * star (unitSign (star (inner ℂ (U i) (V j)) * p.1 +
          (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2))) (cplxGauss.prod cplxGauss) := by
      have hm : AEStronglyMeasurable (fun p : ℂ × ℂ =>
          unitSign p.1 * star (unitSign (star (inner ℂ (U i) (V j)) * p.1 +
            (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2))) (cplxGauss.prod cplxGauss) :=
        ((measurable_unitSign.comp measurable_fst).mul
          (Complex.continuous_conj.measurable.comp
            (measurable_unitSign.comp (by fun_prop)))).aestronglyMeasurable
      refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_star]
      nlinarith [norm_unitSign_le_one p.1,
        norm_unitSign_le_one (star (inner ℂ (U i) (V j)) * p.1 +
          (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2),
        norm_nonneg (unitSign p.1),
        norm_nonneg (unitSign (star (inner ℂ (U i) (V j)) * p.1 +
          (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2))]
    have hF_meas : Measurable (Function.uncurry fun a b : ℂ => unitSign a * star (unitSign b)) :=
      (measurable_unitSign.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (measurable_unitSign.comp measurable_snd))
    rw [integral_cplxGaussPi_unit_pair (by omega) (U i) (V j) (hU i) (hV j)
      (fun a b => unitSign a * star (unitSign b)) hF_meas hint_prod,
      bivariate_unit_kernel hW_le, hUV i j, hUV0 i j]
    exact (hq_eq (inner ℂ (u i) (v j)) hw_le).symm
  simp_rw [hterm]
  exact bilinear_expect_norm_le_M A M hA U V unitSign unitSign measurable_unitSign measurable_unitSign
    norm_unitSign_le_one norm_unitSign_le_one

end ComplexGrothendieckUB
