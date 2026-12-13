module

public import ComplexGrothendieckUB.KernelExpansions
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology Polynomial

lemma centralBinomHalf_nonneg : ∀ j : ℕ, 0 ≤ centralBinomHalf j
  | 0 => by norm_num [centralBinomHalf]
  | j + 1 => by
    rw [centralBinomHalf]
    exact mul_nonneg (centralBinomHalf_nonneg j) (div_nonneg (by positivity) (by positivity))

lemma centralBinomHalf_le_one : ∀ j : ℕ, centralBinomHalf j ≤ 1
  | 0 => by norm_num [centralBinomHalf]
  | j + 1 => by
    rw [centralBinomHalf]
    have hnn := centralBinomHalf_nonneg j
    have ih := centralBinomHalf_le_one j
    have hfrac : ((2 * (j : ℚ) + 1) / (2 * ((j : ℚ) + 1))) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h1 : centralBinomHalf j * ((2 * (j : ℚ) + 1) / (2 * ((j : ℚ) + 1))) ≤
        centralBinomHalf j * 1 := mul_le_mul_of_nonneg_left hfrac hnn
    linarith

theorem hasSum_centralBinomHalf {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ => (centralBinomHalf j : ℝ) * t ^ j) ((1 - t) ^ (-(1 / 2 : ℝ))) := by
  let S : ℝ → ℝ := fun x => ∑' j : ℕ, (centralBinomHalf j : ℝ) * x ^ j
  have hsum : ∀ x : ℝ, |x| < 1 → Summable (fun j : ℕ => (centralBinomHalf j : ℝ) * x ^ j) := by
    intro x hx
    refine Summable.of_norm_bounded (hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable fun j => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Rat.cast_nonneg.mpr (centralBinomHalf_nonneg j)),
      norm_pow, Real.norm_eq_abs]
    have hle : (centralBinomHalf j : ℝ) ≤ 1 := by exact_mod_cast centralBinomHalf_le_one j
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) j) hle
  have hS_deriv : ∀ x : ℝ, |x| < 1 →
      HasDerivAt S (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) x := by
    intro x hx
    obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := ⟨(|x| + 1) / 2, by linarith, by linarith⟩
    have hr0 : 0 < r := (abs_nonneg x).trans_lt hxr
    have hdom_sum : Summable (fun j : ℕ => ((j : ℝ) * r ^ (j - 1))) := by
      have hg : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
        have h1 := hasSum_geometric_of_lt_one hr0.le hr1
        have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_pos hr0])
        exact (h2.summable.add h1.summable).congr fun k => by push_cast; ring
      rw [← summable_nat_add_iff 1]
      refine hg.congr fun k => ?_
      simp
    have hhd : ∀ j : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
        HasDerivAt (fun u : ℝ => (centralBinomHalf j : ℝ) * u ^ j)
          ((centralBinomHalf j : ℝ) * (j : ℝ) * y ^ (j - 1)) y := by
      intro j y _
      have h := (hasDerivAt_pow j y).const_mul (centralBinomHalf j : ℝ)
      convert h using 1; ring
    have hbd : ∀ j : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
        ‖(centralBinomHalf j : ℝ) * (j : ℝ) * y ^ (j - 1)‖ ≤ (j : ℝ) * r ^ (j - 1) := by
      intro j y hy
      have hyr : |y| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      rw [norm_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Rat.cast_nonneg.mpr (centralBinomHalf_nonneg j)),
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j), norm_pow, Real.norm_eq_abs]
      have hc : (centralBinomHalf j : ℝ) ≤ 1 := by exact_mod_cast centralBinomHalf_le_one j
      have hp : |y| ^ (j - 1) ≤ r ^ (j - 1) := pow_le_pow_left₀ (abs_nonneg y) hyr.le _
      calc (centralBinomHalf j : ℝ) * (j : ℝ) * |y| ^ (j - 1)
          ≤ 1 * (j : ℝ) * r ^ (j - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg j)) hp (by positivity) (by positivity)
        _ = (j : ℝ) * r ^ (j - 1) := by ring
    have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hxr)
    have hderiv0 : HasDerivAt S (∑' j : ℕ, (centralBinomHalf j : ℝ) * (j : ℝ) * x ^ (j - 1)) x := by
      refine hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℝ) (F := ℝ)
        (g := fun (j : ℕ) (u : ℝ) => (centralBinomHalf j : ℝ) * u ^ j)
        (g' := fun (j : ℕ) (u : ℝ) => (centralBinomHalf j : ℝ) * (j : ℝ) * u ^ (j - 1))
        (u := fun j : ℕ => (j : ℝ) * r ^ (j - 1)) (t := Metric.ball (0 : ℝ) r) (y₀ := (0 : ℝ))
        hdom_sum Metric.isOpen_ball (convex_ball 0 r).isPreconnected hhd hbd
        (by simpa [Metric.mem_ball, Real.dist_eq] using hr0) (hsum 0 (by simp))
        (by simpa [Metric.mem_ball, Real.dist_eq] using hxr)
    have hshift : (∑' j : ℕ, (centralBinomHalf j : ℝ) * (j : ℝ) * x ^ (j - 1)) =
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j := by
      have hs0 : Summable (fun j : ℕ => (centralBinomHalf j : ℝ) * (j : ℝ) * x ^ (j - 1)) :=
        Summable.of_norm_bounded hdom_sum fun j => hbd j x (by simpa [Metric.mem_ball, Real.dist_eq] using hxr)
      rw [hs0.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.add_sub_cancel]
      refine tsum_congr fun j => by ring
    rwa [hshift] at hderiv0
  have hode : ∀ x : ℝ, |x| < 1 →
      2 * (1 - x) * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) = S x := by
    intro x hx
    have hrec : ∀ j : ℕ,
        2 * ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) =
          (2 * (j : ℝ) + 1) * (centralBinomHalf j : ℝ) := by
      intro j
      have hq : 2 * ((j + 1 : ℕ) : ℚ) * centralBinomHalf (j + 1) =
          (2 * (j : ℚ) + 1) * centralBinomHalf j := by
        rw [centralBinomHalf]
        push_cast
        have hj : (j : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hj]
      exact_mod_cast hq
    have hs1 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) := by
      obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := ⟨(|x| + 1) / 2, by linarith, by linarith⟩
      have hr0 : 0 < r := (abs_nonneg x).trans_lt hxr
      have hg : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
        have h1 := hasSum_geometric_of_lt_one hr0.le hr1
        have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_pos hr0])
        exact (h2.summable.add h1.summable).congr fun k => by push_cast; ring
      refine Summable.of_norm_bounded hg fun k => ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (Rat.cast_nonneg.mpr (centralBinomHalf_nonneg _)),
        norm_pow, Real.norm_eq_abs]
      have hc : (centralBinomHalf (k + 1) : ℝ) ≤ 1 := by exact_mod_cast centralBinomHalf_le_one _
      have hp : |x| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg x) hxr.le k
      calc ((k + 1 : ℕ) : ℝ) * (centralBinomHalf (k + 1) : ℝ) * |x| ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * 1 * r ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hp (by positivity) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * r ^ k := by ring
    have hA : 2 * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) =
        ∑' j : ℕ, (2 * (j : ℝ) + 1) * (centralBinomHalf j : ℝ) * x ^ j := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      have := hrec j
      linear_combination (x ^ j) * this
    have hB : 2 * x * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) =
        ∑' j : ℕ, 2 * (j : ℝ) * (centralBinomHalf j : ℝ) * x ^ j := by
      have hsB : Summable (fun j : ℕ => 2 * (j : ℝ) * (centralBinomHalf j : ℝ) * x ^ j) := by
        rw [← summable_nat_add_iff 1]
        refine (hs1.mul_left (2 * x)).congr fun j => ?_
        rw [pow_succ]; ring
      rw [hsB.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [pow_succ]; ring
    have hsA : Summable (fun j : ℕ => (2 * (j : ℝ) + 1) * (centralBinomHalf j : ℝ) * x ^ j) := by
      refine (hs1.mul_left 2).congr fun j => ?_
      have := hrec j
      linear_combination (x ^ j) * this
    have hsB : Summable (fun j : ℕ => 2 * (j : ℝ) * (centralBinomHalf j : ℝ) * x ^ j) := by
      rw [← summable_nat_add_iff 1]
      refine (hs1.mul_left (2 * x)).congr fun j => ?_
      rw [pow_succ]; ring
    calc 2 * (1 - x) * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j)
        = 2 * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) -
          2 * x * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) := by ring
      _ = (∑' j : ℕ, (2 * (j : ℝ) + 1) * (centralBinomHalf j : ℝ) * x ^ j) -
          (∑' j : ℕ, 2 * (j : ℝ) * (centralBinomHalf j : ℝ) * x ^ j) := by rw [hA, hB]
      _ = ∑' j : ℕ, ((2 * (j : ℝ) + 1) * (centralBinomHalf j : ℝ) * x ^ j -
          2 * (j : ℝ) * (centralBinomHalf j : ℝ) * x ^ j) := (hsA.tsum_sub hsB).symm
      _ = S x := tsum_congr fun j => by ring
  let G : ℝ → ℝ := fun x => (1 - x) * S x ^ 2
  have hG_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt G 0 x := by
    intro x hx
    have hxa : |x| < 1 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 := (hS_deriv x hxa).pow 2
    have hd := h1.mul h2
    have hval := hode x hxa
    have hzero : (0 - 1) * S x ^ 2 +
        (1 - x) * (((2 : ℕ) : ℝ) * S x ^ (2 - 1) *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (centralBinomHalf (j + 1) : ℝ) * x ^ j) = 0 := by
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21, pow_one, Nat.cast_ofNat]
      linear_combination S x * hval
    rw [← hzero]
    exact hd
  have hG_const : G t = G 0 := by
    have hcont : ContinuousOn G (Set.Icc 0 t) :=
      fun x hx => (hG_deriv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ G (interior (Set.Icc 0 t)) :=
      fun x hx => (hG_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn G (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff
        fun x hx => by rw [(hG_deriv x (interior_subset hx)).deriv]
    have hanti : AntitoneOn G (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont hdiff
        fun x hx => by rw [(hG_deriv x (interior_subset hx)).deriv]
    exact le_antisymm (hanti ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0)
      (hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0)
  have hG0 : G 0 = 1 := by
    have hS0 : S 0 = 1 := by
      have hs0 := hsum 0 (by simp)
      rw [show S 0 = ∑' j : ℕ, (centralBinomHalf j : ℝ) * (0 : ℝ) ^ j from rfl, hs0.tsum_eq_zero_add]
      simp [centralBinomHalf]
    simp [G, hS0]
  have hGt : (1 - t) * S t ^ 2 = 1 := hG_const.trans hG0
  have hS_nn : 0 ≤ S t :=
    tsum_nonneg fun j => mul_nonneg (Rat.cast_nonneg.mpr (centralBinomHalf_nonneg j)) (pow_nonneg ht0 j)
  have hS_eq : S t = (1 - t) ^ (-(1 / 2 : ℝ)) := by
    have hpos : 0 < 1 - t := by linarith
    have hrhs_nn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
    have hrhs_sq : (1 - t) * ((1 - t) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
      rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hpos.le,
        mul_inv_cancel₀ hpos.ne']
    have hsq : S t ^ 2 = ((1 - t) ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith
    nlinarith
  rw [← hS_eq]
  exact (hsum t (by rw [abs_of_nonneg ht0]; exact ht1)).hasSum

theorem integral_haagerup_eq_tsum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∫ ψ in (0 : ℝ)..(Real.pi / 2),
      ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
        (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (u : ℂ)) ^ (-(1 / 2 : ℂ))) =
    ∑' j : ℕ, (haagerupAlpha j : ℂ) * (u : ℂ) ^ j := by
  have hreal_int : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
        (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (u : ℂ)) ^ (-(1 / 2 : ℂ)) =
      ((Real.cos ψ ^ 2 * (1 - Real.sin ψ ^ 2 * u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    intro ψ _
    have hsin_le : Real.sin ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
    have hpos : 0 < 1 - Real.sin ψ ^ 2 * u := by nlinarith [sq_nonneg (Real.sin ψ)]
    have hc : (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (u : ℂ)) = ((1 - Real.sin ψ ^ 2 * u : ℝ) : ℂ) := by
      push_cast; ring
    have hexp : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, hexp, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_mul]
  rw [intervalIntegral.integral_congr hreal_int, intervalIntegral.integral_ofReal]
  have htsum_pt : ∀ ψ : ℝ,
      Real.cos ψ ^ 2 * (1 - Real.sin ψ ^ 2 * u) ^ (-(1 / 2 : ℝ)) =
      ∑' j : ℕ, (Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j)) * ((centralBinomHalf j : ℝ) * u ^ j) := by
    intro ψ
    have hsin_le : Real.sin ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
    have ht0 : 0 ≤ Real.sin ψ ^ 2 * u := by positivity
    have ht1 : Real.sin ψ ^ 2 * u < 1 := by nlinarith [sq_nonneg (Real.sin ψ)]
    rw [← (hasSum_centralBinomHalf ht0 ht1).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, ← pow_mul]; ring
  have hsum_int :
      (∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.cos ψ ^ 2 * (1 - Real.sin ψ ^ 2 * u) ^ (-(1 / 2 : ℝ))) =
      ∑' j : ℕ, haagerupAlpha j * u ^ j := by
    simp_rw [htsum_pt]
    have hf_int : ∀ j : ℕ, IntervalIntegrable
        (fun ψ : ℝ => (Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j)) * ((centralBinomHalf j : ℝ) * u ^ j))
        volume 0 (Real.pi / 2) := fun j =>
      (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow _)).mul continuous_const).intervalIntegrable _ _
    have hbd : ∀ j : ℕ, ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        ‖(Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j)) * ((centralBinomHalf j : ℝ) * u ^ j)‖ ≤ u ^ j := by
      intro j ψ _
      have hc1 : Real.cos ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.sin ψ)]
      have hsin_nn : 0 ≤ Real.sin ψ ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j
      have hs1 : Real.sin ψ ^ (2 * j) ≤ 1 := by
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)])
      have hcb : (centralBinomHalf j : ℝ) ≤ 1 := by exact_mod_cast centralBinomHalf_le_one j
      have hcb0 : 0 ≤ (centralBinomHalf j : ℝ) := Rat.cast_nonneg.mpr (centralBinomHalf_nonneg j)
      have hnn : 0 ≤ (Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j)) * ((centralBinomHalf j : ℝ) * u ^ j) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hsin_nn) (mul_nonneg hcb0 (pow_nonneg hu0 j))
      rw [Real.norm_of_nonneg hnn]
      have h1 : Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j) ≤ 1 := by nlinarith [sq_nonneg (Real.cos ψ)]
      have h2 : (centralBinomHalf j : ℝ) * u ^ j ≤ u ^ j := mul_le_of_le_one_left (pow_nonneg hu0 j) hcb
      exact (mul_le_of_le_one_left (mul_nonneg hcb0 (pow_nonneg hu0 j)) h1).trans h2
    have hgeom : Summable (fun j : ℕ => u ^ j) := (hasSum_geometric_of_lt_one hu0 hu1).summable
    have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (F := fun j ψ => (Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j)) * ((centralBinomHalf j : ℝ) * u ^ j))
      (f := fun ψ => ∑' j : ℕ, (Real.cos ψ ^ 2 * Real.sin ψ ^ (2 * j)) * ((centralBinomHalf j : ℝ) * u ^ j))
      (bound := fun j _ => u ^ j)
      (fun j => (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow _)).mul continuous_const).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun ψ hψ => hbd j ψ (Set.uIoc_subset_uIcc hψ))
      (Filter.Eventually.of_forall fun _ _ => hgeom)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun ψ hψ =>
        (Summable.of_norm_bounded hgeom fun j => hbd j ψ (Set.uIoc_subset_uIcc hψ)).hasSum)
    rw [← hswap.tsum_eq]
    refine tsum_congr fun j => ?_
    rw [intervalIntegral.integral_mul_const, integral_cos_sq_mul_sin_pow]
    have hq : Real.pi / 2 * (psiConstRat j : ℝ) * (centralBinomHalf j : ℝ) = haagerupAlpha j := by
      have hrat : (centralBinomHalf j : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) * (psiConstRat j : ℝ) := by
        exact_mod_cast centralBinomHalf_eq_psiConstRat j
      rw [hrat, haagerupAlpha_eq, psiConst, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    linear_combination (u ^ j) * hq
  rw [hsum_int, Complex.ofReal_tsum]
  refine tsum_congr fun j => by push_cast; ring

noncomputable def realRhoPoly (P : Polynomial ℝ) (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (K + 1), Polynomial.C (haagerupAlpha j) * (P * (Polynomial.X * P ^ 2) ^ j)

noncomputable def realRhoPolyRat (P : Polynomial ℚ) (K : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (K + 1), Polynomial.C (haagerupAlphaRat j) * (P * (Polynomial.X * P ^ 2) ^ j)

lemma realRhoPoly_map_rat (P : Polynomial ℚ) (K : ℕ) :
    realRhoPoly (P.map (algebraMap ℚ ℝ)) K =
      Polynomial.C Real.pi * (realRhoPolyRat P K).map (algebraMap ℚ ℝ) := by
  unfold realRhoPoly realRhoPolyRat
  rw [Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    haagerupAlpha, map_mul, eq_ratCast]
  rw [mul_assoc]

lemma differentiable_aeval_real (P : Polynomial ℝ) :
    Differentiable ℂ (fun z : ℂ => Polynomial.aeval z P) := by
  have heq : (fun z : ℂ => Polynomial.aeval z P) =
      fun z : ℂ => ∑ k ∈ Finset.range (P.natDegree + 1), ((P.coeff k : ℝ) : ℂ) * z ^ k := by
    ext z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [heq]
  exact Differentiable.fun_sum fun k _ => (differentiable_id.pow k).const_mul _

noncomputable def realRhoIntegral (P : Polynomial ℝ) (z : ℂ) : ℂ :=
  Polynomial.aeval z P *
    ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
        (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ))

theorem realRho_cauchy_theorem (P : Polynomial ℝ) (K : ℕ) {R B M_P : ℝ}
    (hR : 1 < R) (hB0 : 0 ≤ B) (hB1 : B < 1) (hMP : 0 ≤ M_P)
    (hre_sphere : ∀ z : ℂ, ‖z‖ = R → (z * (Polynomial.aeval z P) ^ 2).re ≤ B)
    (hP_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖Polynomial.aeval z P‖ ≤ M_P) :
    ∃ q : ℕ → ℂ,
      (∀ w : ℂ, ‖w‖ ≤ 1 →
        let wρ := ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k)))
        ∑' j : ℕ, (haagerupAlpha j : ℂ) * (wρ * ((‖wρ‖ : ℂ) ^ (2 * j))) =
          ∑' n : ℕ, q n * (w * ((‖w‖ : ℂ) ^ (2 * n)))) ∧
      (∀ n ≤ K, q n = ((realRhoPoly P K).coeff n : ℂ)) ∧
      (∀ n : ℕ, ‖q n‖ ≤ ((Real.pi / 4) * M_P / Real.sqrt (1 - B)) / R ^ n) := by
  have hR0 : 0 < R := by linarith
  have hδ : 0 < 1 - B := by linarith
  have hP_diff : Differentiable ℂ (fun z : ℂ => Polynomial.aeval z P) := differentiable_aeval_real P
  have hre_disk : ∀ z : ℂ, ‖z‖ ≤ R → (z * (Polynomial.aeval z P) ^ 2).re ≤ B :=
    re_le_closedBall_of_sphere hR0
      (differentiable_id.mul (hP_diff.pow 2)) hre_sphere
  have hre_w : ∀ z : ℂ, ‖z‖ ≤ R → ∀ ψ : ℝ,
      1 - B ≤ (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)).re := by
    intro z hz ψ
    have hre1 : (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)).re =
        1 - Real.sin ψ ^ 2 * (z * (Polynomial.aeval z P) ^ 2).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    rw [hre1]
    have hsin_le : Real.sin ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
    have hzB := hre_disk z hz
    nlinarith [sq_nonneg (Real.sin ψ)]
  have hQ_bound : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖realRhoIntegral P z‖ ≤ (Real.pi / 4) * M_P / Real.sqrt (1 - B) := by
    intro z hz
    unfold realRhoIntegral
    rw [norm_mul]
    have hI_le : ‖∫ ψ in (0 : ℝ)..(Real.pi / 2),
        ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
          (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ))‖ ≤
        (Real.pi / 4) * (Real.sqrt (1 - B))⁻¹ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2)
        (f := fun ψ => ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
          (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ)))
        (by positivity)
      have hpt : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          ‖((Real.cos ψ ^ 2 : ℝ) : ℂ) *
            (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ))‖ ≤
          Real.cos ψ ^ 2 * (Real.sqrt (1 - B))⁻¹ := by
        intro ψ _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (norm_cpow_neg_half_le hδ (hre_w z hz ψ)) (sq_nonneg _)
      have hint_lhs : IntervalIntegrable (fun ψ : ℝ =>
          ‖((Real.cos ψ ^ 2 : ℝ) : ℂ) *
            (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ))‖)
          volume 0 (Real.pi / 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.norm ?_
        refine ContinuousOn.mul (by fun_prop) ?_
        refine ContinuousOn.cpow (by fun_prop) continuousOn_const fun ψ _ =>
          mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z hz ψ))
      have hint_rhs : IntervalIntegrable (fun ψ : ℝ => Real.cos ψ ^ 2 * (Real.sqrt (1 - B))⁻¹)
          volume 0 (Real.pi / 2) :=
        ((Real.continuous_cos.pow 2).mul continuous_const).intervalIntegrable _ _
      have h2 := intervalIntegral.integral_mono_on (by positivity) hint_lhs hint_rhs
        (fun ψ hψ => hpt ψ (by rwa [Set.uIcc_of_le (by positivity)]))
      have hcos_int : ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.cos ψ ^ 2 * (Real.sqrt (1 - B))⁻¹ =
          (Real.pi / 4) * (Real.sqrt (1 - B))⁻¹ := by
        rw [intervalIntegral.integral_mul_const]
        have hc0 := integral_cos_sq_mul_sin_pow 0
        simp only [mul_zero, pow_zero, mul_one, psiConstRat] at hc0
        push_cast at hc0
        rw [hc0]; ring
      exact h1.trans (h2.trans_eq hcos_int)
    calc ‖Polynomial.aeval z P‖ *
          ‖∫ ψ in (0 : ℝ)..(Real.pi / 2),
            ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
              (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ))‖
        ≤ M_P * ((Real.pi / 4) * (Real.sqrt (1 - B))⁻¹) :=
          mul_le_mul (hP_bound z hz) hI_le (norm_nonneg _) hMP
      _ = (Real.pi / 4) * M_P / Real.sqrt (1 - B) := by ring
  let K_int : ℂ → ℝ → ℂ := fun z ψ =>
    ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
      (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ))
  have hQ_cont : ContinuousOn (realRhoIntegral P) (Metric.closedBall 0 R) := by
    unfold realRhoIntegral
    refine (hP_diff.continuous.continuousOn).mul fun z₀ hz₀ => ?_
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (F := K_int)
      (bound := fun _ => (Real.sqrt (1 - B))⁻¹) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hnz : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hc : Continuous (K_int z) := by
        refine Continuous.mul (by fun_prop) ?_
        refine Continuous.cpow (by fun_prop) continuous_const fun ψ =>
          mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z hnz ψ))
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hnz : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      refine Filter.Eventually.of_forall fun ψ _ => ?_
      dsimp only [K_int]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hc1 : Real.cos ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.sin ψ)]
      have hcp := norm_cpow_neg_half_le hδ (hre_w z hnz ψ)
      calc Real.cos ψ ^ 2 * ‖(1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2)) ^ (-(1 / 2 : ℂ))‖
          ≤ 1 * (Real.sqrt (1 - B))⁻¹ :=
            mul_le_mul hc1 hcp (norm_nonneg _) zero_le_one
        _ = (Real.sqrt (1 - B))⁻¹ := one_mul _
    · refine Filter.Eventually.of_forall fun ψ _ => ?_
      have hnz₀ : ‖z₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀
      have hca : ContinuousAt (fun z : ℂ => K_int z ψ) z₀ := by
        refine continuousAt_const.mul ?_
        refine ContinuousAt.cpow ?_ continuousAt_const
          (mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z₀ hnz₀ ψ)))
        exact continuousAt_const.sub (continuousAt_const.mul
          (continuousAt_id.mul (hP_diff.continuous.continuousAt.pow 2)))
      exact hca.continuousWithinAt
  have hQ_diff : DifferentiableOn ℂ (realRhoIntegral P) (Metric.ball 0 R) := by
    intro z₀ hz₀
    have hdP : DifferentiableAt ℂ (fun z : ℂ => Polynomial.aeval z P) z₀ := hP_diff z₀
    have hg_diff : Differentiable ℂ (fun z : ℂ => z * (Polynomial.aeval z P) ^ 2) :=
      differentiable_id.mul (hP_diff.pow 2)
    let g' : ℂ → ℂ := fun z => deriv (fun w : ℂ => w * (Polynomial.aeval w P) ^ 2) z
    have hg'_cont : Continuous g' := hg_diff.deriv.continuous
    obtain ⟨M_g', hM_g'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg'_cont.continuousOn
    let K' : ℂ → ℝ → ℂ := fun z ψ =>
      ((Real.cos ψ ^ 2 : ℝ) : ℂ) *
        ((-(1 / 2 : ℂ)) *
          (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * (Polynomial.aeval z P) ^ 2)) ^ (-(1 / 2 : ℂ) - 1) *
          (-((Real.sin ψ ^ 2 : ℝ) : ℂ) * g' z))
    have hdI : HasDerivAt (fun z : ℂ => ∫ ψ in (0 : ℝ)..(Real.pi / 2), K_int z ψ)
        (∫ ψ in (0 : ℝ)..(Real.pi / 2), K' z₀ ψ) z₀ := by
      have hs : Metric.ball (0 : ℂ) R ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds hz₀
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K_int) (F' := K')
        (bound := fun _ => (1 / 2) * (1 - B) ^ (-(3 / 2 : ℝ)) * max M_g' 0) hs ?_ ?_ ?_ ?_
        intervalIntegrable_const ?_).2
      · filter_upwards [hs] with z hz
        have hnz : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
        have hc : Continuous (K_int z) := by
          refine Continuous.mul (by fun_prop) ?_
          refine Continuous.cpow (by fun_prop) continuous_const fun ψ =>
            mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z hnz ψ))
        exact hc.aestronglyMeasurable
      · have hnz₀ : ‖z₀‖ ≤ R := (mem_ball_zero_iff.mp hz₀).le
        have hc : Continuous (K_int z₀) := by
          refine Continuous.mul (by fun_prop) ?_
          refine Continuous.cpow (by fun_prop) continuous_const fun ψ =>
            mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z₀ hnz₀ ψ))
        exact hc.intervalIntegrable _ _
      · have hnz₀ : ‖z₀‖ ≤ R := (mem_ball_zero_iff.mp hz₀).le
        have hc : Continuous (K' z₀) := by
          refine Continuous.mul (by fun_prop) (Continuous.mul (Continuous.mul continuous_const ?_) (by fun_prop))
          refine Continuous.cpow (by fun_prop) continuous_const fun ψ =>
            mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z₀ hnz₀ ψ))
        exact hc.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ψ _ z hz => ?_
        have hnz : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
        have hw_re : 1 - B ≤ (1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2)).re :=
          hre_w z hnz ψ
        have hw_norm_ge : 1 - B ≤ ‖1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2)‖ :=
          hw_re.trans (Complex.re_le_norm _)
        have hw_ne : 1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hw_norm_ge; linarith
        have hpow_le : ‖(1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2)) ^
            (-(1 / 2 : ℂ) - 1)‖ ≤ (1 - B) ^ (-(3 / 2 : ℝ)) := by
          have hexp : (-(1 / 2 : ℂ) - 1) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          have hnp : 0 < ‖1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2)‖ :=
            hδ.trans_le hw_norm_ge
          rw [hexp, Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re, ← Real.rpow_def_of_pos hnp]
          exact Real.rpow_le_rpow_of_nonpos hδ hw_norm_ge (by norm_num)
        have hc1 : Real.cos ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.sin ψ)]
        have hs1 : Real.sin ψ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
        have hg'_le : ‖g' z‖ ≤ max M_g' 0 :=
          (hM_g' z (by simpa [Metric.mem_closedBall, dist_zero_right] using hnz)).trans (le_max_left _ _)
        dsimp only [K']
        simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          norm_div, norm_one, Complex.norm_ofNat]
        have h1 : Real.cos ψ ^ 2 * ((1 / 2) *
            ‖(1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2)) ^ (-(1 / 2 : ℂ) - 1)‖ *
            (Real.sin ψ ^ 2 * ‖g' z‖)) ≤
            1 * ((1 / 2) * (1 - B) ^ (-(3 / 2 : ℝ)) * (1 * max M_g' 0)) := by
          gcongr
        linarith
      · refine Filter.Eventually.of_forall fun ψ _ z hz => ?_
        have hnz : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
        have hslit : 1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (z * Polynomial.aeval z P ^ 2) ∈ Complex.slitPlane :=
          mem_slitPlane_of_re_pos (hδ.trans_le (hre_w z hnz ψ))
        have hd_inner : HasDerivAt (fun w : ℂ => 1 - ((Real.sin ψ ^ 2 : ℝ) : ℂ) * (w * Polynomial.aeval w P ^ 2))
            (-((Real.sin ψ ^ 2 : ℝ) : ℂ) * g' z) z := by
          have h := (hasDerivAt_const z (1 : ℂ)).sub ((hg_diff z).hasDerivAt.const_mul ((Real.sin ψ ^ 2 : ℝ) : ℂ))
          convert h using 1; ring
        have hd_cpow := hd_inner.cpow_const hslit (c := -(1 / 2 : ℂ))
        have hmul := hd_cpow.const_mul ((Real.cos ψ ^ 2 : ℝ) : ℂ)
        exact hmul
    exact (hdP.mul hdI.differentiableAt).differentiableWithinAt
  let Rnn : NNReal := ⟨R, hR0.le⟩
  have hRnn : 0 < Rnn := hR0
  have hQ_dcc : DiffContOnCl ℂ (realRhoIntegral P) (Metric.ball 0 Rnn) := by
    refine ⟨hQ_diff, ?_⟩
    change ContinuousOn (realRhoIntegral P) (closure (Metric.ball (0 : ℂ) R))
    rw [closure_ball (0 : ℂ) hR0.ne']
    exact hQ_cont
  have hfps : HasFPowerSeriesOnBall (realRhoIntegral P) (cauchyPowerSeries (realRhoIntegral P) 0 Rnn) 0 Rnn :=
    hQ_dcc.hasFPowerSeriesOnBall hRnn
  let q : ℕ → ℂ := fun n => cauchyPowerSeries (realRhoIntegral P) 0 Rnn n (fun _ => 1)
  have hR_coe : (Rnn : ENNReal) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR0.le).symm
  refine ⟨q, ?_, ?_, ?_⟩
  ·
    intro w hw
    let x : ℝ := ‖w‖ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx1 : x ≤ 1 := by nlinarith [norm_nonneg w]
    have hx_ball : (x : ℂ) ∈ Metric.eball (0 : ℂ) Rnn := by
      simp only [Metric.mem_eball, edist_zero_right, hR_coe]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx0]
      exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (hx1.trans_lt hR)
    have hsum_q : HasSum (fun n : ℕ => q n * ((x : ℂ) ^ n)) (realRhoIntegral P (x : ℂ)) := by
      have h := hfps.hasSum hx_ball
      simp only [zero_add] at h
      refine h.congr_fun fun n => ?_
      dsimp only [q]
      simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
        one_pow, smul_eq_mul]
      ring
    have hwρ_eq :
        (∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k)))) =
        w * Polynomial.aeval (x : ℂ) P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (P.coeff k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k))) = w * ((P.coeff k : ℂ) * (x : ℂ) ^ k)
      simp only [x, pow_mul, Complex.ofReal_pow]
      ring
    have hPx_real : Polynomial.aeval (x : ℂ) P = ((P.eval x : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast
      refine Finset.sum_congr rfl fun k _ => by simp
    have hu_lt : x * (P.eval x) ^ 2 < 1 := by
      have hxz : ‖(x : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith
      have hre := hre_disk (x : ℂ) hxz
      rw [hPx_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      linarith
    have hu_nn : 0 ≤ x * (P.eval x) ^ 2 := by positivity
    have hQ_x : realRhoIntegral P (x : ℂ) =
        Polynomial.aeval (x : ℂ) P *
          ∑' j : ℕ, (haagerupAlpha j : ℂ) * ((x * (P.eval x) ^ 2 : ℝ) : ℂ) ^ j := by
      unfold realRhoIntegral
      congr 1
      have hrew : (x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2 = ((x * P.eval x ^ 2 : ℝ) : ℂ) := by
        rw [hPx_real]; push_cast; ring
      rw [hrew, integral_haagerup_eq_tsum hu_nn hu_lt]
    dsimp only
    rw [hwρ_eq]
    have hnorm_wρ : ‖w * Polynomial.aeval (x : ℂ) P‖ ^ 2 = x * (P.eval x) ^ 2 := by
      rw [norm_mul, mul_pow, hPx_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have htsum_lhs : ∑' j : ℕ, (haagerupAlpha j : ℂ) *
          (w * Polynomial.aeval (x : ℂ) P * ((‖w * Polynomial.aeval (x : ℂ) P‖ : ℂ) ^ (2 * j))) =
        w * realRhoIntegral P (x : ℂ) := by
      rw [hQ_x, ← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [pow_mul, ← Complex.ofReal_pow, hnorm_wρ]
      ring
    have htsum_rhs : ∑' n : ℕ, q n * (w * ((‖w‖ : ℂ) ^ (2 * n))) =
        w * realRhoIntegral P (x : ℂ) := by
      rw [← hsum_q.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [x, pow_mul, Complex.ofReal_pow]
      ring
    rw [htsum_lhs, htsum_rhs]
  ·
    have hcoeff_zero : ∀ n ≤ K, q n - ((realRhoPoly P K).coeff n : ℂ) = 0 := by
      let a : ℕ → ℂ := fun m => q m - ((realRhoPoly P K).coeff m : ℂ)
      have ha_sum : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          HasSum (fun m : ℕ => a m * (x : ℂ) ^ m)
            (realRhoIntegral P (x : ℂ) - Polynomial.aeval (x : ℂ) (realRhoPoly P K)) := by
        intro x hx0 hx1
        have hx_ball : (x : ℂ) ∈ Metric.eball (0 : ℂ) Rnn := by
          simp only [Metric.mem_eball, edist_zero_right, hR_coe]
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx0]
          exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (hx1.trans_lt hR)
        have hq_hs : HasSum (fun m : ℕ => q m * (x : ℂ) ^ m) (realRhoIntegral P (x : ℂ)) := by
          have h := hfps.hasSum hx_ball
          simp only [zero_add] at h
          refine h.congr_fun fun m => ?_
          dsimp only [q]
          simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
            one_pow, smul_eq_mul]
          ring
        have hp_hs : HasSum (fun m : ℕ => (((realRhoPoly P K).coeff m : ℝ) : ℂ) * (x : ℂ) ^ m)
            (Polynomial.aeval (x : ℂ) (realRhoPoly P K)) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
          rw [Finset.mem_range, not_lt] at hm
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
        refine (hq_hs.sub hp_hs).congr_fun fun m => by dsimp only [a]; ring
      have hrem_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          ‖realRhoIntegral P (x : ℂ) - Polynomial.aeval (x : ℂ) (realRhoPoly P K)‖ ≤ C * x ^ (K + 1) := by
        let C : ℝ := M_P * (M_P ^ 2) ^ (K + 1) * (1 - B)⁻¹
        refine ⟨C, by positivity, fun x hx0 hx1 => ?_⟩
        have hPx_real : Polynomial.aeval (x : ℂ) P = ((P.eval x : ℝ) : ℂ) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
          push_cast; refine Finset.sum_congr rfl fun k _ => by simp
        have hxz : ‖(x : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith
        have hu_lt : x * (P.eval x) ^ 2 < 1 := by
          have hre := hre_disk (x : ℂ) hxz
          rw [hPx_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
          linarith
        have hu_leB : x * (P.eval x) ^ 2 ≤ B := by
          have hre := hre_disk (x : ℂ) hxz
          rw [hPx_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
          exact hre
        have hu_nn : 0 ≤ x * (P.eval x) ^ 2 := by positivity
        have hP_le : |P.eval x| ≤ M_P := by
          have := hP_bound (x : ℂ) hxz
          rwa [hPx_real, Complex.norm_real, Real.norm_eq_abs] at this
        have hQ_ser : realRhoIntegral P (x : ℂ) =
            ∑' j : ℕ, (haagerupAlpha j : ℂ) * (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ j) := by
          unfold realRhoIntegral
          have hrew : (x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2 = ((x * P.eval x ^ 2 : ℝ) : ℂ) := by
            rw [hPx_real]; push_cast; ring
          rw [hrew, integral_haagerup_eq_tsum hu_nn hu_lt, ← tsum_mul_left]
          refine tsum_congr fun j => by ring
        have hPoly_eq : Polynomial.aeval (x : ℂ) (realRhoPoly P K) =
            ∑ j ∈ Finset.range (K + 1),
              (haagerupAlpha j : ℂ) * (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ j) := by
          unfold realRhoPoly
          simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          rfl
        have hs_all : Summable (fun j : ℕ =>
            (haagerupAlpha j : ℂ) * (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ j)) := by
          refine Summable.of_norm_bounded (summable_haagerupAlpha.mul_right M_P) fun j => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (haagerupAlpha_nonneg j), norm_pow]
          have hu_pow : ‖(x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2‖ ^ j ≤ 1 := by
            have h1 : ‖(x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2‖ = x * (P.eval x) ^ 2 := by
              rw [hPx_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
                Real.norm_of_nonneg hu_nn]
            rw [h1]
            exact pow_le_one₀ hu_nn hu_lt.le
          have hPnorm : ‖Polynomial.aeval (x : ℂ) P‖ ≤ M_P := hP_bound (x : ℂ) hxz
          calc haagerupAlpha j * (‖Polynomial.aeval (x : ℂ) P‖ * ‖(x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2‖ ^ j)
              ≤ haagerupAlpha j * (M_P * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hPnorm hu_pow (by positivity) hMP) (haagerupAlpha_nonneg j)
            _ = haagerupAlpha j * M_P := by ring
        rw [hQ_ser, hPoly_eq, ← hs_all.sum_add_tsum_nat_add (K + 1), add_sub_cancel_left]
        have htail_norm : ∀ j : ℕ,
            ‖(haagerupAlpha (j + (K + 1)) : ℂ) *
              (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ (j + (K + 1)))‖ ≤
            (M_P * (M_P ^ 2) ^ (K + 1) * x ^ (K + 1)) * B ^ j := by
          intro j
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (haagerupAlpha_nonneg _), norm_pow]
          have hα1 : haagerupAlpha (j + (K + 1)) ≤ 1 := by
            have hq : haagerupAlphaRat (j + (K + 1)) ≤ 1 / (2 * 1 * 2) := by
              have hle := haagerupAlphaRat_le (j + (K + 1))
              have h1 : (1 : ℚ) ≤ ((j + (K + 1) + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos _
              have h2 : (2 : ℚ) ≤ ((j + (K + 1) + 2 : ℕ) : ℚ) := by norm_cast; omega
              have hd : (2 * 1 * 2 : ℚ) ≤ 2 * ((j + (K + 1) + 1 : ℕ) : ℚ) * ((j + (K + 1) + 2 : ℕ) : ℚ) := by
                nlinarith
              exact hle.trans (one_div_le_one_div_of_le (by norm_num) hd)
            have hqr : (haagerupAlphaRat (j + (K + 1)) : ℝ) ≤ 1 / 4 := by
              have hq' : haagerupAlphaRat (j + (K + 1)) ≤ (1 / 4 : ℚ) := hq.trans (by norm_num)
              have hcast : ((haagerupAlphaRat (j + (K + 1)) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) :=
                Rat.cast_le.mpr hq'
              norm_num at hcast
              exact hcast
            unfold haagerupAlpha
            have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
            nlinarith [Real.pi_pos, hqr]
          have h1 : ‖(x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2‖ = x * (P.eval x) ^ 2 := by
            rw [hPx_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
              Real.norm_of_nonneg hu_nn]
          rw [h1, pow_add]
          have hBj : (x * P.eval x ^ 2) ^ j ≤ B ^ j := pow_le_pow_left₀ hu_nn hu_leB j
          have hK1 : (x * P.eval x ^ 2) ^ (K + 1) ≤ (M_P ^ 2) ^ (K + 1) * x ^ (K + 1) := by
            rw [mul_pow, mul_comm (x ^ (K + 1))]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
            refine pow_le_pow_left₀ (sq_nonneg _) ?_ (K + 1)
            have : P.eval x ^ 2 = |P.eval x| ^ 2 := (sq_abs _).symm
            rw [this]
            exact pow_le_pow_left₀ (abs_nonneg _) hP_le 2
          have hPnorm : ‖Polynomial.aeval (x : ℂ) P‖ ≤ M_P := hP_bound (x : ℂ) hxz
          calc haagerupAlpha (j + (K + 1)) * (‖Polynomial.aeval (x : ℂ) P‖ *
                ((x * P.eval x ^ 2) ^ j * (x * P.eval x ^ 2) ^ (K + 1)))
              ≤ 1 * (M_P * (B ^ j * ((M_P ^ 2) ^ (K + 1) * x ^ (K + 1)))) := by
                gcongr
            _ = (M_P * (M_P ^ 2) ^ (K + 1) * x ^ (K + 1)) * B ^ j := by ring
        have hgeomB : HasSum (fun j : ℕ => (M_P * (M_P ^ 2) ^ (K + 1) * x ^ (K + 1)) * B ^ j)
            ((M_P * (M_P ^ 2) ^ (K + 1) * x ^ (K + 1)) * (1 - B)⁻¹) :=
          (hasSum_geometric_of_lt_one hB0 hB1).mul_left _
        have hsum_norm : Summable (fun j : ℕ =>
            ‖(haagerupAlpha (j + (K + 1)) : ℂ) *
              (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ (j + (K + 1)))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_norm hgeomB.summable
        calc ‖∑' j : ℕ, (haagerupAlpha (j + (K + 1)) : ℂ) *
              (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ (j + (K + 1)))‖
            ≤ ∑' j : ℕ, ‖(haagerupAlpha (j + (K + 1)) : ℂ) *
              (Polynomial.aeval (x : ℂ) P * ((x : ℂ) * Polynomial.aeval (x : ℂ) P ^ 2) ^ (j + (K + 1)))‖ :=
              norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' j : ℕ, (M_P * (M_P ^ 2) ^ (K + 1) * x ^ (K + 1)) * B ^ j :=
              hsum_norm.tsum_le_tsum htail_norm hgeomB.summable
          _ = (M_P * (M_P ^ 2) ^ (K + 1) * x ^ (K + 1)) * (1 - B)⁻¹ := hgeomB.tsum_eq
          _ = C * x ^ (K + 1) := by dsimp only [C]; ring
      obtain ⟨C, hC0, hCbd⟩ := hrem_bd
      have ha_summable1 : Summable (fun m : ℕ => ‖a m‖) := by
        have hq_norm : ∀ m : ℕ, ‖q m‖ ≤ ((Real.pi / 4) * M_P / Real.sqrt (1 - B)) / R ^ m := by
          intro m
          dsimp only [q]
          rw [cauchyPowerSeries_apply]
          have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) R,
              ‖((1 : ℂ) / (z - 0)) ^ m • (z - 0)⁻¹ • realRhoIntegral P z‖ ≤
                (R⁻¹ ^ m * R⁻¹) * ((Real.pi / 4) * M_P / Real.sqrt (1 - B)) := by
            intro z hz
            have hnz : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [sub_zero, one_div, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_inv,
              hnz, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (hQ_bound z hnz.le) (by positivity)
          have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le hbd_sph
          have heq : R * ((R⁻¹ ^ m * R⁻¹) * ((Real.pi / 4) * M_P / Real.sqrt (1 - B))) =
              ((Real.pi / 4) * M_P / Real.sqrt (1 - B)) / R ^ m := by
            rw [inv_pow]; field_simp [hR0.ne']
          exact hci.trans_eq heq
        have hq_sum : Summable (fun m : ℕ => ‖q m‖) := by
          have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hR0.le) (inv_lt_one_of_one_lt₀ hR)).summable.mul_left
            ((Real.pi / 4) * M_P / Real.sqrt (1 - B))
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hg
          have := hq_norm m
          rw [div_eq_mul_inv, ← inv_pow] at this
          exact this
        have hp_sum : Summable (fun m : ℕ => ‖((realRhoPoly P K).coeff m : ℂ)‖) := by
          refine summable_of_ne_finset_zero (s := Finset.range ((realRhoPoly P K).natDegree + 1)) fun m hm => ?_
          rw [Finset.mem_range, not_lt] at hm
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
        exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => norm_sub_le (q m) _) (hq_sum.add hp_sum)
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hnK
        by_contra hne
        have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
        let S_tail : ℝ := ∑' m : ℕ, ‖a (m + (n + 1))‖
        have hS_nn : 0 ≤ S_tail := tsum_nonneg fun _ => norm_nonneg _
        let x : ℝ := min 1 (‖a n‖ / (2 * (C + S_tail + 1)))
        have hx_pos : 0 < x := lt_min zero_lt_one (div_pos hpos (by positivity))
        have hx1 : x ≤ 1 := min_le_left _ _
        have hhs := ha_sum x hx_pos.le hx1
        have hrem_eq : realRhoIntegral P (x : ℂ) - Polynomial.aeval (x : ℂ) (realRhoPoly P K) =
            (x : ℂ) ^ n * (a n + (x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m) := by
          rw [← hhs.tsum_eq, ← hhs.summable.sum_add_tsum_nat_add n]
          have hhead : ∑ m ∈ Finset.range n, a m * (x : ℂ) ^ m = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            rw [Finset.mem_range] at hm
            dsimp only [a]
            rw [ih m hm (by omega), zero_mul]
          rw [hhead, zero_add]
          have hs_shift : Summable (fun m : ℕ => a (m + n) * (x : ℂ) ^ (m + n)) :=
            (summable_nat_add_iff n).mpr hhs.summable
          rw [hs_shift.tsum_eq_zero_add, zero_add, mul_add, ← tsum_mul_left, ← tsum_mul_left]
          congr 1
          · ring
          · refine tsum_congr fun m => ?_
            have hadd : m + 1 + n = m + (n + 1) := by omega
            rw [hadd, pow_add, pow_add, pow_one]
            ring
        have hsum_tail_norm : Summable (fun m : ℕ => ‖a (m + (n + 1)) * (x : ℂ) ^ m‖) := by
          have hs0 : Summable (fun m : ℕ => ‖a (m + (n + 1))‖) := (summable_nat_add_iff (n + 1)).mpr ha_summable1
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs0
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx_pos.le hx1)
        have htail_le : ‖∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖ ≤ S_tail := by
          have hs0 : Summable (fun m : ℕ => ‖a (m + (n + 1))‖) := (summable_nat_add_iff (n + 1)).mpr ha_summable1
          calc ‖∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖
              ≤ ∑' m : ℕ, ‖a (m + (n + 1)) * (x : ℂ) ^ m‖ := norm_tsum_le_tsum_norm hsum_tail_norm
            _ ≤ ∑' m : ℕ, ‖a (m + (n + 1))‖ := hsum_tail_norm.tsum_le_tsum (fun m => by
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
                exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx_pos.le hx1)) hs0
        have hbd1 : x ^ n * ‖a n + (x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖ ≤ C * x ^ (K + 1) := by
          have := hCbd x hx_pos.le hx1
          rw [hrem_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at this
          exact this
        have hbd2 : ‖a n + (x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖ ≤ C * x := by
          have hpow : x ^ (K + 1) ≤ x ^ n * x := by
            rw [← pow_succ]
            exact pow_le_pow_of_le_one hx_pos.le hx1 (by omega)
          have hmul : x ^ n * ‖a n + (x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖ ≤ x ^ n * (C * x) := by
            calc x ^ n * ‖a n + (x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖
                ≤ C * x ^ (K + 1) := hbd1
              _ ≤ C * (x ^ n * x) := mul_le_mul_of_nonneg_left hpow hC0
              _ = x ^ n * (C * x) := by ring
          exact le_of_mul_le_mul_left hmul (pow_pos hx_pos n)
        have htri : ‖a n‖ - x * S_tail ≤ ‖a n + (x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖ := by
          have h1 := norm_sub_norm_le (a n) (-((x : ℂ) * ∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m))
          rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at h1
          have h2 : x * ‖∑' m : ℕ, a (m + (n + 1)) * (x : ℂ) ^ m‖ ≤ x * S_tail :=
            mul_le_mul_of_nonneg_left htail_le hx_pos.le
          linarith
        have hx_small : x * (C + S_tail + 1) ≤ ‖a n‖ / 2 := by
          have hx_le : x ≤ ‖a n‖ / (2 * (C + S_tail + 1)) := min_le_right _ _
          have hd_pos : 0 < C + S_tail + 1 := by positivity
          have h := mul_le_mul_of_nonneg_right hx_le hd_pos.le
          have heq : ‖a n‖ / (2 * (C + S_tail + 1)) * (C + S_tail + 1) = ‖a n‖ / 2 := by
            field_simp [hd_pos.ne']
          linarith
        linarith
    exact fun n hn => sub_eq_zero.mp (hcoeff_zero n hn)
  ·
    intro n
    dsimp only [q]
    rw [cauchyPowerSeries_apply]
    have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖((1 : ℂ) / (z - 0)) ^ n • (z - 0)⁻¹ • realRhoIntegral P z‖ ≤
          (R⁻¹ ^ n * R⁻¹) * ((Real.pi / 4) * M_P / Real.sqrt (1 - B)) := by
      intro z hz
      have hnz : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [sub_zero, one_div, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_inv,
        hnz, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQ_bound z hnz.le) (by positivity)
    have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le hbd_sph
    have heq : R * ((R⁻¹ ^ n * R⁻¹) * ((Real.pi / 4) * M_P / Real.sqrt (1 - B))) =
        ((Real.pi / 4) * M_P / Real.sqrt (1 - B)) / R ^ n := by
      rw [inv_pow]
      field_simp [hR0.ne']
    exact hci.trans_eq heq

end ComplexGrothendieckUB
