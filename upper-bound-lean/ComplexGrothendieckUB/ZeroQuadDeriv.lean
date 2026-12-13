module

public import ComplexGrothendieckUB.ZeroQuadKernels


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

theorem summable_poly_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * r ^ n) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    rw [zero_pow hn0, mul_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    let ρ : ℝ := (1 + r) / 2
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hrρ : 1 < ρ / r := by
      rw [one_lt_div hr_pos]; dsimp only [ρ]; linarith
    have htend : Tendsto (fun n : ℕ => ((n : ℝ) ^ k) / (ρ / r) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k hrρ
    have hev : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ k * r ^ n ≤ (2 : ℝ) ^ k * ρ ^ n := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ k) / (ρ / r) ^ n < 1 :=
        htend.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [h1, eventually_ge_atTop (1 : ℕ)] with n hn hge
      have hpos_d : 0 < (ρ / r) ^ n := pow_pos (by linarith) n
      have hnk : (n : ℝ) ^ k ≤ (ρ / r) ^ n := ((div_lt_one hpos_d).mp hn).le
      have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have hgeR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        push_cast; linarith
      have hpow2 : ((n + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle2 k
      calc ((n + 1 : ℕ) : ℝ) ^ k * r ^ n
          ≤ ((2 : ℝ) ^ k * (n : ℝ) ^ k) * r ^ n := mul_le_mul_of_nonneg_right hpow2 (pow_nonneg hr0 n)
        _ ≤ ((2 : ℝ) ^ k * (ρ / r) ^ n) * r ^ n := by
            gcongr
        _ = (2 : ℝ) ^ k * ρ ^ n := by
            rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
    have hgeom : Summable (fun n : ℕ => (2 : ℝ) ^ k * ρ ^ n) :=
      (hasSum_geometric_of_lt_one hρ0 hρ1).summable.mul_left _
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    exact hn

lemma abs_psiP_le (p : ℕ) (hp : p ≤ 2) {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) (n : ℕ) :
    |psiP p t n| ≤ (6 * T ^ 2 + 6 * T + 6) * ((n + 1 : ℕ) : ℝ) ^ 2 * (T / (1 + T)) ^ (n - 2) := by
  have hT0 : 0 < T := ht.trans_le hT
  have h1t : 1 ≤ 1 + t := by linarith
  have hr_le : t / (1 + t) ≤ T / (1 + T) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hr_nn : 0 ≤ t / (1 + t) := by positivity
  have hR_nn : 0 ≤ T / (1 + T) := by positivity
  have hR_le1 : T / (1 + T) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpow_mono : ∀ m : ℕ, (t / (1 + t)) ^ m ≤ (T / (1 + T)) ^ m := fun m =>
    pow_le_pow_left₀ hr_nn hr_le m
  have h1le_c : (1 : ℝ) ≤ 6 * T ^ 2 + 6 * T + 6 := by nlinarith [sq_nonneg T]
  have h1le_n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  rcases Nat.le_succ_iff.mp hp with hp1 | rfl
  · rcases Nat.le_succ_iff.mp hp1 with hp0 | rfl
    · have hpz : p = 0 := Nat.eq_zero_of_le_zero hp0
      subst hpz
      simp only [psiP, psi0]
      rw [abs_of_nonneg (by positivity)]
      have h1 : t ^ n / (1 + t) ^ (n + 2) ≤ (t / (1 + t)) ^ n := by
        rw [div_pow, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
        have htn : 0 ≤ t ^ n * (1 + t) ^ n := mul_nonneg (pow_nonneg ht.le n) (pow_nonneg (by linarith) n)
        nlinarith
      have h2 : (T / (1 + T)) ^ n ≤ (T / (1 + T)) ^ (n - 2) :=
        pow_le_pow_of_le_one hR_nn hR_le1 (Nat.sub_le n 2)
      have h3 : (t / (1 + t)) ^ n ≤ (T / (1 + T)) ^ (n - 2) := (hpow_mono n).trans h2
      have h4 : (T / (1 + T)) ^ (n - 2) ≤ (6 * T ^ 2 + 6 * T + 6) * ((n + 1 : ℕ) : ℝ) ^ 2 * (T / (1 + T)) ^ (n - 2) := by
        have hmul : 1 ≤ (6 * T ^ 2 + 6 * T + 6) * ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_nonneg hR_nn (n - 2)]
      exact h1.trans (h3.trans h4)
    ·
      simp only [psiP]
      cases n with
      | zero =>
        simp only [psi1, Nat.zero_sub, pow_zero, mul_one, zero_add, Nat.cast_one, one_pow]
        rw [abs_of_nonneg (by positivity)]
        have h1 : 2 / (1 + t) ^ 3 ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ zero_le_one h1t 3]
        nlinarith [sq_nonneg T]
      | succ m =>
        simp only [psi1]
        rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht.le m),
          abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 + t) (m + 4))]
        have hnum : |2 * t - ((m + 1 : ℕ) : ℝ)| ≤ (2 * T + 1) * ((m + 2 : ℕ) : ℝ) := by
          have h1 : |2 * t - ((m + 1 : ℕ) : ℝ)| ≤ 2 * t + ((m + 1 : ℕ) : ℝ) := by
            calc |2 * t - ((m + 1 : ℕ) : ℝ)| ≤ |2 * t| + |((m + 1 : ℕ) : ℝ)| := abs_sub _ _
              _ = 2 * t + ((m + 1 : ℕ) : ℝ) := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
          have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
          nlinarith
        have hpow : t ^ m / (1 + t) ^ (m + 4) ≤ (T / (1 + T)) ^ (m + 1 - 2) := by
          have h1 : t ^ m / (1 + t) ^ (m + 4) ≤ (t / (1 + t)) ^ m := by
            rw [div_pow, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
            have h4 : (1 : ℝ) ≤ (1 + t) ^ 4 := by
              have hsq : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
              nlinarith
            have htm : 0 ≤ t ^ m * (1 + t) ^ m := mul_nonneg (pow_nonneg ht.le m) (pow_nonneg (by linarith) m)
            nlinarith
          have h2 : (T / (1 + T)) ^ m ≤ (T / (1 + T)) ^ (m + 1 - 2) :=
            pow_le_pow_of_le_one hR_nn hR_le1 (by omega)
          exact h1.trans ((hpow_mono m).trans h2)
        have hrew : |2 * t - ((m + 1 : ℕ) : ℝ)| * t ^ m / (1 + t) ^ (m + 4) =
            |2 * t - ((m + 1 : ℕ) : ℝ)| * (t ^ m / (1 + t) ^ (m + 4)) := mul_div_assoc _ _ _
        rw [hrew]
        have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        have hm2 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hcoef : (2 * T + 1) * ((m + 2 : ℕ) : ℝ) ≤ (6 * T ^ 2 + 6 * T + 6) * ((m + 2 : ℕ) : ℝ) ^ 2 := by
          nlinarith [sq_nonneg T]
        exact (mul_le_mul hnum hpow (by positivity) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hcoef (by positivity))
  ·
    simp only [psiP]
    cases n with
    | zero =>
      simp only [psi2, Nat.zero_sub, pow_zero, mul_one, zero_add, Nat.cast_one, one_pow]
      rw [abs_of_nonneg (by positivity)]
      have h1 : 6 / (1 + t) ^ 4 ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (1 + t) ^ 4 := by
          have hsq : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      nlinarith [sq_nonneg T]
    | succ m =>
      cases m with
      | zero =>
        simp only [psi2, show 1 - 2 = 0 from rfl, pow_zero, mul_one]
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (1 + t) ^ 5)]
        have hnum : |6 * t - 6| ≤ 6 * T + 6 := by
          calc |6 * t - 6| ≤ |6 * t| + |6| := abs_sub _ _
            _ = 6 * t + 6 := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
            _ ≤ 6 * T + 6 := by linarith
        have hden : (1 : ℝ) ≤ (1 + t) ^ 5 := by
          have h2 : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
          have h4 : (1 : ℝ) ≤ (1 + t) ^ 4 := by nlinarith
          have : (1 + t) ^ 5 = (1 + t) ^ 4 * (1 + t) := by ring
          nlinarith
        have hdiv : |6 * t - 6| / (1 + t) ^ 5 ≤ 6 * T + 6 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg (6 * t - 6)]
        have hrhs : 6 * T + 6 ≤ (6 * T ^ 2 + 6 * T + 6) * ((0 + 1 + 1 : ℕ) : ℝ) ^ 2 := by
          norm_num; nlinarith [sq_nonneg T]
        exact hdiv.trans hrhs
      | succ k =>
        simp only [psi2, show k + 2 - 2 = k from by omega]
        rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht.le k),
          abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 + t) (k + 6))]
        have hnum : |6 * t ^ 2 - 6 * ((k + 2 : ℕ) : ℝ) * t + ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)| ≤
            (6 * T ^ 2 + 6 * T + 6) * ((k + 3 : ℕ) : ℝ) ^ 2 := by
          have htri : |6 * t ^ 2 - 6 * ((k + 2 : ℕ) : ℝ) * t + ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)| ≤
              6 * t ^ 2 + 6 * ((k + 2 : ℕ) : ℝ) * t + ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
            have h1 := abs_add_le (6 * t ^ 2 - 6 * ((k + 2 : ℕ) : ℝ) * t)
              (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
            have h2 := abs_sub (6 * t ^ 2) (6 * ((k + 2 : ℕ) : ℝ) * t)
            rw [abs_of_nonneg (by positivity : 0 ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))] at h1
            rw [abs_of_nonneg (by positivity : 0 ≤ 6 * t ^ 2),
              abs_of_nonneg (by positivity : 0 ≤ 6 * ((k + 2 : ℕ) : ℝ) * t)] at h2
            linarith
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 3)
          have hk2 : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ k + 3)
          have hk3 : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 3)
          have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.le hT 2
          have hA : 6 * t ^ 2 ≤ 6 * T ^ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by nlinarith [sq_nonneg T]
          have hk2sq : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hB : 6 * ((k + 2 : ℕ) : ℝ) * t ≤ 6 * T * ((k + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hC : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 6 * ((k + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
          linarith
        have hpow : t ^ k / (1 + t) ^ (k + 6) ≤ (T / (1 + T)) ^ k := by
          have h1 : t ^ k / (1 + t) ^ (k + 6) ≤ (t / (1 + t)) ^ k := by
            rw [div_pow, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
            have h2 : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
            have h6 : (1 : ℝ) ≤ (1 + t) ^ 6 := by
              have : (1 + t) ^ 6 = ((1 + t) ^ 2) ^ 3 := by ring
              nlinarith [sq_nonneg ((1 + t) ^ 2)]
            have htk : 0 ≤ t ^ k * (1 + t) ^ k := mul_nonneg (pow_nonneg ht.le k) (pow_nonneg (by linarith) k)
            nlinarith
          exact h1.trans (hpow_mono k)
        have hrew : |6 * t ^ 2 - 6 * ((k + 2 : ℕ) : ℝ) * t + ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)| *
              t ^ k / (1 + t) ^ (k + 6) =
            |6 * t ^ 2 - 6 * ((k + 2 : ℕ) : ℝ) * t + ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)| *
              (t ^ k / (1 + t) ^ (k + 6)) := mul_div_assoc _ _ _
        rw [hrew]
        exact mul_le_mul hnum hpow (by positivity) (by positivity)

lemma norm_zqBasis_le (p : ℕ) (hp : p ≤ 2) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    ‖zqBasis p t z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3 := by
  unfold zqBasis
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hex : Real.exp (-t * ‖z‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (‖z‖)])
  have hz1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have h1ge : 1 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg (‖z‖)]
  have hpow : ‖z‖ ^ (2 * p) ≤ (1 + ‖z‖ ^ 2) ^ 2 := by
    rw [pow_mul]
    have hle1 : (‖z‖ ^ 2) ^ p ≤ (1 + ‖z‖ ^ 2) ^ p :=
      pow_le_pow_left₀ (sq_nonneg _) (by linarith) p
    have hle2 : (1 + ‖z‖ ^ 2) ^ p ≤ (1 + ‖z‖ ^ 2) ^ 2 :=
      pow_le_pow_right₀ h1ge hp
    exact hle1.trans hle2
  calc ‖z‖ * (‖z‖ ^ (2 * p) * Real.exp (-t * ‖z‖ ^ 2))
      ≤ ‖z‖ * (‖z‖ ^ (2 * p) * 1) := by gcongr
    _ ≤ (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ 2 := by
        rw [mul_one]
        exact mul_le_mul hz1 hpow (by positivity) (by positivity)
    _ = (1 + ‖z‖ ^ 2) ^ 3 := by ring

lemma one_add_Z2_sq_le {w : ℂ} (hw : ‖w‖ ≤ 1) (p : ℂ × ℂ) :
    1 + ‖star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2‖ ^ 2 ≤
      2 * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have hσ1 : σ ≤ 1 := by
    have h1 : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    calc σ = Real.sqrt (1 - ‖w‖ ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have hZ : ‖star w * p.1 + (σ : ℂ) * p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    calc ‖star w * p.1 + (σ : ℂ) * p.2‖
        ≤ ‖star w * p.1‖ + ‖(σ : ℂ) * p.2‖ := norm_add_le _ _
      _ = ‖w‖ * ‖p.1‖ + σ * ‖p.2‖ := by
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      _ = ‖p.1‖ + ‖p.2‖ := by ring
  have hsq : ‖star w * p.1 + (σ : ℂ) * p.2‖ ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    have h1 : ‖star w * p.1 + (σ : ℂ) * p.2‖ ^ 2 ≤ (‖p.1‖ + ‖p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hZ 2
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  nlinarith [sq_nonneg (‖p.1‖), sq_nonneg (‖p.2‖)]

theorem step_left_deriv (p : ℕ) (hp : p ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (G : ℂ → ℂ) (hG_meas : Measurable G) (hG_bd : ∀ z : ℂ, ‖G z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3)
    (b : ℕ → ℝ) (C_b : ℝ) (hCb : 0 ≤ C_b) (hb_bd : ∀ n : ℕ, |b n| ≤ C_b * ((n + 1 : ℕ) : ℝ) ^ 2)
    (hstep_eq : ∀ t : ℝ, 0 < t →
      ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        zqBasis p t z₁ * star (G (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
        ∂cplxGauss ∂cplxGauss =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP p t n * b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) :
    ∀ t : ℝ, 0 < t →
      ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        zqBasis (p + 1) t z₁ * star (G (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
        ∂cplxGauss ∂cplxGauss =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP (p + 1) t n * b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  intro t₀ ht₀
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  let Z₂ : ℂ × ℂ → ℂ := fun q => star w * q.1 + (σ : ℂ) * q.2
  let ν : Measure (ℂ × ℂ) := cplxGauss.prod cplxGauss
  let F : ℝ → ℂ × ℂ → ℂ := fun t q => zqBasis p t q.1 * star (G (Z₂ q))
  let F' : ℝ → ℂ × ℂ → ℂ := fun t q => -(zqBasis (p + 1) t q.1 * star (G (Z₂ q)))
  have hZ_meas : Measurable Z₂ := by unfold Z₂; fun_prop
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) ν := fun t => by
    have hB : Measurable (zqBasis p t) := by unfold zqBasis; fun_prop
    exact ((hB.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp (hG_meas.comp hZ_meas))).aestronglyMeasurable
  have hF'_meas : ∀ t : ℝ, AEStronglyMeasurable (F' t) ν := fun t => by
    have hB : Measurable (zqBasis (p + 1) t) := by unfold zqBasis; fun_prop
    exact (((hB.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp (hG_meas.comp hZ_meas))).neg).aestronglyMeasurable
  have hdom_bd : ∀ (k : ℕ) (_hk : k ≤ 2) (t : ℝ) (_ht : 0 ≤ t) (q : ℂ × ℂ),
      ‖zqBasis k t q.1 * star (G (Z₂ q))‖ ≤ 8 * ((1 + ‖q.1‖ ^ 2) ^ 6 * (1 + ‖q.2‖ ^ 2) ^ 6) := by
    intro k hk t ht q
    rw [norm_mul, norm_star]
    have h1 := norm_zqBasis_le k hk ht q.1
    have h2 : ‖G (Z₂ q)‖ ≤ (2 * (1 + ‖q.1‖ ^ 2) * (1 + ‖q.2‖ ^ 2)) ^ 3 :=
      (hG_bd (Z₂ q)).trans (pow_le_pow_left₀ (by positivity) (one_add_Z2_sq_le hw q) 3)
    have h3 : 1 ≤ (1 + ‖q.2‖ ^ 2) ^ 3 := by
      have : 1 ≤ 1 + ‖q.2‖ ^ 2 := by linarith [sq_nonneg (‖q.2‖)]
      exact one_le_pow₀ this
    calc ‖zqBasis k t q.1‖ * ‖G (Z₂ q)‖
        ≤ (1 + ‖q.1‖ ^ 2) ^ 3 * (2 * (1 + ‖q.1‖ ^ 2) * (1 + ‖q.2‖ ^ 2)) ^ 3 :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 8 * ((1 + ‖q.1‖ ^ 2) ^ 6 * (1 + ‖q.2‖ ^ 2) ^ 3) := by ring
      _ ≤ 8 * ((1 + ‖q.1‖ ^ 2) ^ 6 * ((1 + ‖q.2‖ ^ 2) ^ 3 * (1 + ‖q.2‖ ^ 2) ^ 3)) := by
          gcongr
          nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖q.2‖ ^ 2) 3]
      _ = 8 * ((1 + ‖q.1‖ ^ 2) ^ 6 * (1 + ‖q.2‖ ^ 2) ^ 6) := by ring
  have hdom_int : Integrable (fun q : ℂ × ℂ => 8 * ((1 + ‖q.1‖ ^ 2) ^ 6 * (1 + ‖q.2‖ ^ 2) ^ 6)) ν :=
    (integrable_prod_cplxGauss_poly 6).const_mul 8
  have hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t) ν := fun t ht =>
    hdom_int.mono' (hF_meas t) (Filter.Eventually.of_forall fun q => hdom_bd p (by omega) t ht q)
  have hF'_int : ∀ t : ℝ, 0 ≤ t → Integrable (F' t) ν := fun t ht =>
    hdom_int.mono' (hF'_meas t) (Filter.Eventually.of_forall fun q => by
      dsimp only [F']; rw [norm_neg]; exact hdom_bd (p + 1) (by omega) t ht q)
  have hball_pos : ∀ t ∈ Metric.ball t₀ (t₀ / 2), 0 < t ∧ t ≤ 3 * t₀ / 2 := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hd_lhs : HasDerivAt (fun t : ℝ => ∫ q : ℂ × ℂ, F t q ∂ν) (∫ q : ℂ × ℂ, F' t₀ q ∂ν) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun q => 8 * ((1 + ‖q.1‖ ^ 2) ^ 6 * (1 + ‖q.2‖ ^ 2) ^ 6))
      (Metric.ball_mem_nhds t₀ (half_pos ht₀))
      (Filter.Eventually.of_forall hF_meas)
      (hF_int t₀ ht₀.le) (hF'_meas t₀)
      (Filter.Eventually.of_forall fun q t ht => by
        dsimp only [F']; rw [norm_neg]
        exact hdom_bd (p + 1) (by omega) t (hball_pos t ht).1.le q)
      hdom_int
      (Filter.Eventually.of_forall fun q t _ => by
        dsimp only [F, F', zqBasis]
        have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-x * ‖q.1‖ ^ 2))
            ((-‖q.1‖ ^ 2) * Real.exp (-t * ‖q.1‖ ^ 2)) t := by
          have h1 : HasDerivAt (fun x : ℝ => -x * ‖q.1‖ ^ 2) (-‖q.1‖ ^ 2) t := by
            have h := (hasDerivAt_neg t).mul_const (‖q.1‖ ^ 2)
            convert h using 1; ring
          have h2 := h1.exp
          convert h2 using 1; ring
        have hd_real : HasDerivAt (fun x : ℝ => ‖q.1‖ ^ (2 * p) * Real.exp (-x * ‖q.1‖ ^ 2))
            (-(‖q.1‖ ^ (2 * (p + 1)) * Real.exp (-t * ‖q.1‖ ^ 2))) t := by
          have h := hd_exp.const_mul (‖q.1‖ ^ (2 * p))
          convert h using 1
          rw [mul_add, mul_one, pow_add]; ring
        have hd_c : HasDerivAt (fun x : ℝ => ((‖q.1‖ ^ (2 * p) * Real.exp (-x * ‖q.1‖ ^ 2) : ℝ) : ℂ))
            ((-(‖q.1‖ ^ (2 * (p + 1)) * Real.exp (-t * ‖q.1‖ ^ 2)) : ℝ) : ℂ) t :=
          hd_real.ofReal_comp
        have hd_all := (hd_c.const_mul q.1).mul_const (star (G (Z₂ q)))
        convert hd_all using 1
        push_cast; ring)).2
  let T : ℝ := 3 * t₀ / 2
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let R : ℝ := T / (1 + T)
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let g : ℕ → ℝ → ℂ := fun n t =>
    (((((n + 1 : ℕ) : ℝ) * psiP p t n * b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))
  let g' : ℕ → ℝ → ℂ := fun n t =>
    (((((n + 1 : ℕ) : ℝ) * (-psiP (p + 1) t n) * b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))
  let C_u : ℝ := (6 * T ^ 2 + 6 * T + 6) * C_b
  let u : ℕ → ℝ := fun n => C_u * ((n + 1 : ℕ) : ℝ) ^ 5 * R ^ (n - 2)
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 2]
    have hs := (summable_poly_mul_geom hR0 hR1 5).mul_left (C_u * (3 : ℝ) ^ 5)
    refine Summable.of_nonneg_of_le (fun _ => by unfold u C_u; positivity) (fun m => ?_) hs
    dsimp only [u]
    have hsub : m + 2 - 2 = m := by omega
    rw [hsub]
    have hle : ((m + 2 + 1 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : ((m + 2 + 1 : ℕ) : ℝ) ^ 5 ≤ (3 : ℝ) ^ 5 * ((m + 1 : ℕ) : ℝ) ^ 5 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 5
    have hCu : 0 ≤ C_u := by unfold C_u; positivity
    calc C_u * ((m + 2 + 1 : ℕ) : ℝ) ^ 5 * R ^ m
        ≤ C_u * ((3 : ℝ) ^ 5 * ((m + 1 : ℕ) : ℝ) ^ 5) * R ^ m := by gcongr
      _ = C_u * (3 : ℝ) ^ 5 * (((m + 1 : ℕ) : ℝ) ^ 5 * R ^ m) := by ring
  have hg_deriv : ∀ n t, t ∈ Metric.ball t₀ (t₀ / 2) → HasDerivAt (g n) (g' n t) t := by
    intro n t ht
    have ht_pos := (hball_pos t ht).1
    have hdp : HasDerivAt (fun x : ℝ => psiP p x n) (-psiP (p + 1) t n) t := by
      rcases Nat.le_succ_iff.mp hp with hp0 | rfl
      · have hpz : p = 0 := Nat.eq_zero_of_le_zero hp0
        subst hpz; exact hasDerivAt_psi0 ht_pos n
      · exact hasDerivAt_psi1 ht_pos n
    have hreal : HasDerivAt (fun x : ℝ => ((n + 1 : ℕ) : ℝ) * psiP p x n * b n)
        (((n + 1 : ℕ) : ℝ) * (-psiP (p + 1) t n) * b n) t :=
      (hdp.const_mul ((n + 1 : ℕ) : ℝ)).mul_const (b n)
    exact (hreal.ofReal_comp).mul_const (w * ((‖w‖ : ℂ) ^ (2 * n)))
  have hg'_bd : ∀ n t, t ∈ Metric.ball t₀ (t₀ / 2) → ‖g' n t‖ ≤ u n := by
    intro n t ht
    have ⟨ht_pos, ht_le⟩ := hball_pos t ht
    dsimp only [g', u, C_u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w)]
    have hw1 : ‖w‖ * ‖w‖ ^ (2 * n) ≤ 1 := by
      have hp' := pow_le_one₀ (norm_nonneg w) hw (n := 2 * n)
      nlinarith [norm_nonneg w]
    have hpsi := abs_psiP_le (p + 1) (by omega) ht_pos ht_le n
    have hb := hb_bd n
    calc ((n + 1 : ℕ) : ℝ) * |psiP (p + 1) t n| * |b n| * (‖w‖ * ‖w‖ ^ (2 * n))
        ≤ ((n + 1 : ℕ) : ℝ) * ((6 * T ^ 2 + 6 * T + 6) * ((n + 1 : ℕ) : ℝ) ^ 2 * R ^ (n - 2)) *
            (C_b * ((n + 1 : ℕ) : ℝ) ^ 2) * 1 := by
          gcongr
      _ = (6 * T ^ 2 + 6 * T + 6) * C_b * ((n + 1 : ℕ) : ℝ) ^ 5 * R ^ (n - 2) := by ring
  have hg0_sum : Summable (fun n : ℕ => g n t₀) := by
    refine Summable.of_norm_bounded hu_sum fun n => ?_
    dsimp only [g, u, C_u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w)]
    have hw1 : ‖w‖ * ‖w‖ ^ (2 * n) ≤ 1 := by
      have hp' := pow_le_one₀ (norm_nonneg w) hw (n := 2 * n)
      nlinarith [norm_nonneg w]
    have htT : t₀ ≤ T := by change t₀ ≤ 3 * t₀ / 2; linarith
    have hpsi := abs_psiP_le p (by omega) ht₀ htT n
    have hb := hb_bd n
    calc ((n + 1 : ℕ) : ℝ) * |psiP p t₀ n| * |b n| * (‖w‖ * ‖w‖ ^ (2 * n))
        ≤ ((n + 1 : ℕ) : ℝ) * ((6 * T ^ 2 + 6 * T + 6) * ((n + 1 : ℕ) : ℝ) ^ 2 * R ^ (n - 2)) *
            (C_b * ((n + 1 : ℕ) : ℝ) ^ 2) * 1 := by
          gcongr
      _ = (6 * T ^ 2 + 6 * T + 6) * C_b * ((n + 1 : ℕ) : ℝ) ^ 5 * R ^ (n - 2) := by ring
  have hd_rhs : HasDerivAt (fun t : ℝ => ∑' n : ℕ, g n t) (∑' n : ℕ, g' n t₀) t₀ :=
    hasDerivAt_tsum_of_isPreconnected (α := ℕ) (𝕜 := ℝ) (F := ℂ)
      hu_sum Metric.isOpen_ball (convex_ball t₀ (t₀ / 2)).isPreconnected hg_deriv hg'_bd
      (Metric.mem_ball_self (by positivity)) hg0_sum (Metric.mem_ball_self (by positivity))
  have heq_ev : (fun t : ℝ => ∫ q : ℂ × ℂ, F t q ∂ν) =ᶠ[𝓝 t₀] (fun t : ℝ => ∑' n : ℕ, g n t) := by
    filter_upwards [Metric.ball_mem_nhds t₀ (half_pos ht₀)] with t ht
    have ht_pos := (hball_pos t ht).1
    rw [integral_prod _ (hF_int t ht_pos.le)]
    exact hstep_eq t ht_pos
  have huniq := (hd_lhs.congr_of_eventuallyEq heq_ev.symm).unique hd_rhs
  have hneg_lhs : ∫ q : ℂ × ℂ, F' t₀ q ∂ν =
      -(∫ z₁ : ℂ, ∫ z₂ : ℂ, zqBasis (p + 1) t₀ z₁ * star (G (Z₂ (z₁, z₂))) ∂cplxGauss ∂cplxGauss) := by
    dsimp only [F']
    rw [integral_neg, integral_prod _ (by
      have h := (hF'_int t₀ ht₀.le).neg
      refine h.congr (Filter.Eventually.of_forall fun q => by dsimp only [F']; simp))]
  have hneg_rhs : (∑' n : ℕ, g' n t₀) =
      -(∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP (p + 1) t₀ n * b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    dsimp only [g']; push_cast; ring
  rw [hneg_lhs, hneg_rhs] at huniq
  exact neg_inj.mp huniq

lemma abs_psiP_poly_bound (q : ℕ) (hq : q ≤ 2) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |psiP q t n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2 := by
  refine ⟨6 * t ^ 2 + 6 * t + 6, by positivity, fun n => ?_⟩
  have h := abs_psiP_le q hq ht (le_refl t) n
  have hr_le : t / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpow : (t / (1 + t)) ^ (n - 2) ≤ 1 := pow_le_one₀ (by positivity) hr_le
  exact h.trans (mul_le_of_le_one_right (by positivity) hpow)

lemma abs_psiConst_poly_bound (n : ℕ) : |psiConst n| ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [psiConst, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr (psiConstRat_nonneg n)))]
  have hq : (psiConstRat n : ℝ) ≤ 1 := by
    have hle : psiConstRat n ≤ 1 := by
      induction n with
      | zero => norm_num [psiConstRat]
      | succ k ih =>
        rw [psiConstRat]
        have hf : (2 * (k : ℚ) + 1) / (2 * ((k : ℚ) + 2)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_left hf (psiConstRat_nonneg k)).trans (by linarith)
    exact_mod_cast hle
  have hsp : Real.sqrt Real.pi ≤ 2 := by
    have h4 : Real.pi ≤ 4 := Real.pi_le_four
    calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  nlinarith [Real.sqrt_nonneg Real.pi]

lemma integrable_bivariate_of_poly_bound {w : ℂ} (hw : ‖w‖ ≤ 1) (Φ Ψ : ℂ → ℂ)
    (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦb : ∀ z, ‖Φ z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3) (hΨb : ∀ z, ‖Ψ z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3) :
    Integrable (fun p : ℂ × ℂ =>
      Φ p.1 * star (Ψ (star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2)))
      (cplxGauss.prod cplxGauss) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ =>
      Φ p.1 * star (Ψ (star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2)))
      (cplxGauss.prod cplxGauss) :=
    ((hΦm.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp (hΨm.comp (by fun_prop)))).aestronglyMeasurable
  refine ((integrable_prod_cplxGauss_poly 6).const_mul 8).mono' hm (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_star]
  have h2 : ‖Ψ (star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2)‖ ≤
      (2 * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) ^ 3 :=
    (hΨb _).trans (pow_le_pow_left₀ (by positivity) (one_add_Z2_sq_le hw p) 3)
  have h3 : 1 ≤ (1 + ‖p.2‖ ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg (‖p.2‖)])
  calc ‖Φ p.1‖ * ‖Ψ (star w * p.1 + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * p.2)‖
      ≤ (1 + ‖p.1‖ ^ 2) ^ 3 * (2 * (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) ^ 3 :=
        mul_le_mul (hΦb p.1) h2 (norm_nonneg _) (by positivity)
    _ = 8 * ((1 + ‖p.1‖ ^ 2) ^ 6 * (1 + ‖p.2‖ ^ 2) ^ 3) := by ring
    _ ≤ 8 * ((1 + ‖p.1‖ ^ 2) ^ 6 * ((1 + ‖p.2‖ ^ 2) ^ 3 * (1 + ‖p.2‖ ^ 2) ^ 3)) := by
        gcongr; nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖p.2‖ ^ 2) 3]
    _ = 8 * ((1 + ‖p.1‖ ^ 2) ^ 6 * (1 + ‖p.2‖ ^ 2) ^ 6) := by ring

lemma swap_schur_kernel {w : ℂ} (hw : ‖w‖ ≤ 1) (Φ Ψ : ℂ → ℂ)
    (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦb : ∀ z, ‖Φ z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3) (hΨb : ∀ z, ‖Ψ z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3)
    (a b : ℕ → ℝ)
    (hrev : ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        Ψ z₁ * star (Φ (star (star w) * z₁ + (Real.sqrt (1 - ‖star w‖ ^ 2) : ℂ) * z₂))
        ∂cplxGauss ∂cplxGauss =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * b n * a n) : ℝ) : ℂ) * (star w * ((‖star w‖ : ℂ) ^ (2 * n)))) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      Φ z₁ * star (Ψ (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * a n * b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  have hsw : ‖star w‖ ≤ 1 := by rwa [norm_star]
  rw [swap_bivariate_expect hw Φ Ψ hΦm hΨm
    (integrable_bivariate_of_poly_bound hw Φ Ψ hΦm hΨm hΦb hΨb)
    (integrable_bivariate_of_poly_bound hsw Ψ Φ hΨm hΦm hΨb hΦb), hrev]
  change Complex.conjCLE (∑' n : ℕ, _) = _
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr fun n => ?_
  simp only [Complex.conjCLE_apply, map_mul, map_pow, Complex.conj_ofReal,
    Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.norm_conj]
  push_cast; ring

theorem bivariate_exp_pq_kernel (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      zqBasis p t₁ z₁ * star (zqBasis q t₂ (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP p t₁ n * psiP q t₂ n) : ℝ) : ℂ) *
      (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  have h_p0 : ∀ (p' : ℕ), p' ≤ 2 → ∀ {w' : ℂ}, ‖w'‖ ≤ 1 → ∀ {u₁ u₂ : ℝ}, 0 < u₁ → 0 < u₂ →
      ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        zqBasis p' u₁ z₁ * star (zqBasis 0 u₂ (star w' * z₁ + (Real.sqrt (1 - ‖w'‖ ^ 2) : ℂ) * z₂))
        ∂cplxGauss ∂cplxGauss =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP p' u₁ n * psiP 0 u₂ n) : ℝ) : ℂ) *
        (w' * ((‖w'‖ : ℂ) ^ (2 * n))) := by
    intro p' hp' w' hw' u₁ u₂ hu₁ hu₂
    have h00 : ∀ t : ℝ, 0 < t →
        ∫ z₁ : ℂ, ∫ z₂ : ℂ,
          zqBasis 0 t z₁ * star (zqBasis 0 u₂ (star w' * z₁ + (Real.sqrt (1 - ‖w'‖ ^ 2) : ℂ) * z₂))
          ∂cplxGauss ∂cplxGauss =
        ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP 0 t n * psiP 0 u₂ n) : ℝ) : ℂ) *
          (w' * ((‖w'‖ : ℂ) ^ (2 * n))) := by
      intro t ht
      have hker := bivariate_exp_kernel hw' ht.le hu₂.le
      have hser := kernel_series_psi0 ht.le hu₂.le hw'
      refine (Eq.trans ?_ (hker.trans hser))
      refine integral_congr_ae (Filter.Eventually.of_forall fun z₁ =>
        integral_congr_ae (Filter.Eventually.of_forall fun z₂ => ?_))
      simp only [zqBasis, mul_zero, pow_zero, one_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
      ring
    obtain ⟨C0, hC0, hB0⟩ := abs_psiP_poly_bound 0 (by omega) hu₂
    have h10 := step_left_deriv 0 (by omega) hw' (zqBasis 0 u₂) (by unfold zqBasis; fun_prop)
      (norm_zqBasis_le 0 (by omega) hu₂.le) (psiP 0 u₂) C0 hC0 hB0 h00
    have h20 := step_left_deriv 1 (by omega) hw' (zqBasis 0 u₂) (by unfold zqBasis; fun_prop)
      (norm_zqBasis_le 0 (by omega) hu₂.le) (psiP 0 u₂) C0 hC0 hB0 h10
    rcases Nat.le_succ_iff.mp hp' with h1 | rfl
    · rcases Nat.le_succ_iff.mp h1 with h0 | rfl
      · have : p' = 0 := Nat.eq_zero_of_le_zero h0; subst this; exact h00 u₁ hu₁
      · exact h10 u₁ hu₁
    · exact h20 u₁ hu₁
  have h0q : ∀ t : ℝ, 0 < t →
      ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        zqBasis 0 t z₁ * star (zqBasis q t₂ (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
        ∂cplxGauss ∂cplxGauss =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP 0 t n * psiP q t₂ n) : ℝ) : ℂ) *
        (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    intro t ht
    refine swap_schur_kernel hw (zqBasis 0 t) (zqBasis q t₂)
      (by unfold zqBasis; fun_prop) (by unfold zqBasis; fun_prop)
      (norm_zqBasis_le 0 (by omega) ht.le) (norm_zqBasis_le q hq ht₂.le)
      (psiP 0 t) (psiP q t₂) ?_
    exact h_p0 q hq (by rwa [norm_star]) ht₂ ht
  obtain ⟨Cq, hCq, hBq⟩ := abs_psiP_poly_bound q hq ht₂
  have h1q := step_left_deriv 0 (by omega) hw (zqBasis q t₂) (by unfold zqBasis; fun_prop)
    (norm_zqBasis_le q hq ht₂.le) (psiP q t₂) Cq hCq hBq h0q
  have h2q := step_left_deriv 1 (by omega) hw (zqBasis q t₂) (by unfold zqBasis; fun_prop)
    (norm_zqBasis_le q hq ht₂.le) (psiP q t₂) Cq hCq hBq h1q
  rcases Nat.le_succ_iff.mp hp with h1 | rfl
  · rcases Nat.le_succ_iff.mp h1 with h0 | rfl
    · have : p = 0 := Nat.eq_zero_of_le_zero h0; subst this; exact h0q t₁ ht₁
    · exact h1q t₁ ht₁
  · exact h2q t₁ ht₁

theorem bivariate_p_unit_kernel (p : ℕ) (hp : p ≤ 2) {w : ℂ} (hw : ‖w‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      zqBasis p t z₁ * star (unitSign (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP p t n * psiConst n) : ℝ) : ℂ) *
      (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  have hunit_bd : ∀ z : ℂ, ‖unitSign z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3 := fun z =>
    (norm_unitSign_le_one z).trans (one_le_pow₀ (by linarith [sq_nonneg (‖z‖)]))
  have h0u : ∀ u : ℝ, 0 < u →
      ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        zqBasis 0 u z₁ * star (unitSign (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
        ∂cplxGauss ∂cplxGauss =
      ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiP 0 u n * psiConst n) : ℝ) : ℂ) *
        (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    intro u hu
    refine swap_schur_kernel hw (zqBasis 0 u) unitSign
      (by unfold zqBasis; fun_prop) measurable_unitSign
      (norm_zqBasis_le 0 (by omega) hu.le) hunit_bd (psiP 0 u) psiConst ?_
    exact bivariate_unit_exp_kernel (by rwa [norm_star]) hu.le
  have h1u := step_left_deriv 0 (by omega) hw unitSign measurable_unitSign hunit_bd
    psiConst 2 (by norm_num) abs_psiConst_poly_bound h0u
  have h2u := step_left_deriv 1 (by omega) hw unitSign measurable_unitSign hunit_bd
    psiConst 2 (by norm_num) abs_psiConst_poly_bound h1u
  rcases Nat.le_succ_iff.mp hp with h1 | rfl
  · rcases Nat.le_succ_iff.mp h1 with h0 | rfl
    · have : p = 0 := Nat.eq_zero_of_le_zero h0; subst this; exact h0u t ht
    · exact h1u t ht
  · exact h2u t ht

theorem bivariate_unit_p_kernel (q : ℕ) (hq : q ≤ 2) {w : ℂ} (hw : ‖w‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      unitSign z₁ * star (zqBasis q t (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * psiConst n * psiP q t n) : ℝ) : ℂ) *
      (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  have hunit_bd : ∀ z : ℂ, ‖unitSign z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3 := fun z =>
    (norm_unitSign_le_one z).trans (one_le_pow₀ (by linarith [sq_nonneg (‖z‖)]))
  refine swap_schur_kernel hw unitSign (zqBasis q t)
    measurable_unitSign (by unfold zqBasis; fun_prop)
    hunit_bd (norm_zqBasis_le q hq ht.le) psiConst (psiP q t) ?_
  exact bivariate_p_unit_kernel q hq (by rwa [norm_star]) ht

end ComplexGrothendieckUB
