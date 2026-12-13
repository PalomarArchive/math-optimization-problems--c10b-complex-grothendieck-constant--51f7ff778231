module

public import ComplexGrothendieckUB.ZeroQuadDeriv


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

noncomputable def zqLam (k : Fin 9) : ℝ := (2 : ℝ) ^ k.val / 16

lemma zqLam_pos (k : Fin 9) : 0 < zqLam k := by unfold zqLam; positivity

lemma zqLam_le_16 (k : Fin 9) : zqLam k ≤ 16 := by
  unfold zqLam
  have hk : k.val ≤ 8 := by omega
  have h2 : (2 : ℝ) ^ k.val ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hk
  norm_num at h2
  linarith

noncomputable def zqBasisIdx (i : Fin 28) (z : ℂ) : ℂ :=
  if i.val = 0 then unitSign z
  else if h1 : i.val < 10 then zqBasis 0 (zqLam ⟨i.val - 1, by omega⟩) z
  else if h2 : i.val < 19 then zqBasis 1 (zqLam ⟨i.val - 10, by omega⟩) z
  else zqBasis 2 (zqLam ⟨i.val - 19, by omega⟩) z

noncomputable def zqRadialIdx (i : Fin 28) (t : ℝ) : ℝ :=
  if i.val = 0 then 1
  else if h1 : i.val < 10 then t * Real.exp (-zqLam ⟨i.val - 1, by omega⟩ * t ^ 2)
  else if h2 : i.val < 19 then t ^ 3 * Real.exp (-zqLam ⟨i.val - 10, by omega⟩ * t ^ 2)
  else t ^ 5 * Real.exp (-zqLam ⟨i.val - 19, by omega⟩ * t ^ 2)

noncomputable def zqPsiIdx (i : Fin 28) (n : ℕ) : ℝ :=
  if i.val = 0 then psiConst n
  else if h1 : i.val < 10 then psi0 (zqLam ⟨i.val - 1, by omega⟩) n
  else if h2 : i.val < 19 then psi1 (zqLam ⟨i.val - 10, by omega⟩) n
  else psi2 (zqLam ⟨i.val - 19, by omega⟩) n

noncomputable def zqPhi (c : Fin 28 → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin 28, c i * zqBasisIdx i z

noncomputable def zqRadial (c : Fin 28 → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin 28, c i * (zqRadialIdx i t : ℂ)

noncomputable def zqCoeff (c : Fin 28 → ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin 28, c i * (zqPsiIdx i n : ℂ)

noncomputable def zqSeriesCoeff (cf cg : Fin 28 → ℂ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (zqCoeff cf n * star (zqCoeff cg n)).re

lemma measurable_zqBasisIdx (i : Fin 28) : Measurable (zqBasisIdx i) := by
  unfold zqBasisIdx
  split_ifs
  · exact measurable_unitSign
  · unfold zqBasis; fun_prop
  · unfold zqBasis; fun_prop
  · unfold zqBasis; fun_prop

lemma measurable_zqPhi (c : Fin 28 → ℂ) : Measurable (zqPhi c) := by
  unfold zqPhi
  refine Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_zqBasisIdx i)

lemma norm_zqBasisIdx_le (i : Fin 28) (z : ℂ) : ‖zqBasisIdx i z‖ ≤ (1 + ‖z‖ ^ 2) ^ 3 := by
  unfold zqBasisIdx
  split_ifs with h0 h1 h2
  · exact (norm_unitSign_le_one z).trans (one_le_pow₀ (by linarith [sq_nonneg (‖z‖)]))
  · exact norm_zqBasis_le 0 (by omega) (zqLam_pos _).le z
  · exact norm_zqBasis_le 1 (by omega) (zqLam_pos _).le z
  · exact norm_zqBasis_le 2 (by omega) (zqLam_pos _).le z

lemma zqPhi_eq_unitSign_mul_radial (c : Fin 28 → ℂ) (z : ℂ) :
    zqPhi c z = unitSign z * zqRadial c ‖z‖ := by
  unfold zqPhi zqRadial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : zqBasisIdx i z = unitSign z * (zqRadialIdx i ‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · subst hz
      unfold zqBasisIdx zqBasis unitSign
      split_ifs <;> simp
    · have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      unfold zqBasisIdx zqRadialIdx zqBasis unitSign
      simp only [hz, ↓reduceIte]
      split_ifs with h0 h1 h2
      · simp
      · push_cast; field_simp [hzn]
      · push_cast; field_simp [hzn]
      · push_cast; field_simp [hzn]
  rw [h1]; ring

lemma norm_zqPhi_le_one {c : Fin 28 → ℂ} (hc : ∀ t : ℝ, 0 ≤ t → ‖zqRadial c t‖ ≤ 1) (z : ℂ) :
    ‖zqPhi c z‖ ≤ 1 := by
  rw [zqPhi_eq_unitSign_mul_radial, norm_mul]
  have h1 := norm_unitSign_le_one z
  have h2 := hc ‖z‖ (norm_nonneg z)
  nlinarith [norm_nonneg (unitSign z), norm_nonneg (zqRadial c ‖z‖)]

theorem bivariate_zqIdx_kernel (i j : Fin 28) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      zqBasisIdx i z₁ * star (zqBasisIdx j (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) *
      (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  unfold zqBasisIdx zqPsiIdx
  split_ifs with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2''
  · simpa only [haagerupAlpha_eq, sq, mul_assoc] using bivariate_unit_kernel hw
  · exact bivariate_unit_p_kernel 0 (by omega) hw (zqLam_pos _)
  · exact bivariate_unit_p_kernel 1 (by omega) hw (zqLam_pos _)
  · exact bivariate_unit_p_kernel 2 (by omega) hw (zqLam_pos _)
  · exact bivariate_p_unit_kernel 0 (by omega) hw (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 0 0 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 0 1 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 0 2 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_p_unit_kernel 1 (by omega) hw (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 1 0 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 1 1 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 1 2 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_p_unit_kernel 2 (by omega) hw (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 2 0 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 2 1 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)
  · exact bivariate_exp_pq_kernel 2 2 (by omega) (by omega) hw (zqLam_pos _) (zqLam_pos _)

lemma summable_zqIdx_pair (i j : Fin 28) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun n : ℕ =>
      (((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) := by
  have hw1 : ∀ n : ℕ, ‖w‖ * ‖w‖ ^ (2 * n) ≤ 1 := fun n => by
    have := pow_le_one₀ (norm_nonneg w) hw (n := 2 * n)
    nlinarith [norm_nonneg w]
  have h16 : ∀ k : Fin 9, (0 : ℝ) < zqLam k ∧ zqLam k ≤ 16 := fun k => ⟨zqLam_pos k, zqLam_le_16 k⟩
  have hterm_norm : ∀ n : ℕ,
      ‖(((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))‖ ≤
        ((n + 1 : ℕ) : ℝ) * |zqPsiIdx i n| * |zqPsiIdx j n| := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w)]
    exact mul_le_of_le_one_right (by positivity) (hw1 n)
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · refine Summable.of_norm_bounded summable_haagerupAlpha fun n => (hterm_norm n).trans ?_
      simp only [zqPsiIdx, hi0, hj0, ↓reduceIte, haagerupAlpha_eq, sq]
      have hpc_nn : 0 ≤ psiConst n :=
        mul_nonneg (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr (psiConstRat_nonneg n))
      rw [abs_of_nonneg hpc_nn]
      linarith
    · have hexp : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |zqPsiIdx j n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2 * (16 / 17 : ℝ) ^ (n - 2) := by
        refine ⟨6 * 16 ^ 2 + 6 * 16 + 6, by positivity, fun n => ?_⟩
        have h1617 : (16 : ℝ) / (1 + 16) = 16 / 17 := by norm_num
        rw [← h1617]
        unfold zqPsiIdx
        simp only [hj0, ↓reduceIte]
        split_ifs with h1 h2
        · simpa [psiP] using abs_psiP_le 0 (by omega) (zqLam_pos _) (zqLam_le_16 _) n
        · simpa [psiP] using abs_psiP_le 1 (by omega) (zqLam_pos _) (zqLam_le_16 _) n
        · simpa [psiP] using abs_psiP_le 2 (by omega) (zqLam_pos _) (zqLam_le_16 _) n
      obtain ⟨C, hC0, hCbd⟩ := hexp
      have hs : Summable (fun n : ℕ => (2 * C) * ((n + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ (n - 2)) := by
        rw [← summable_nat_add_iff 2]
        have hg := (summable_poly_mul_geom (by norm_num : (0 : ℝ) ≤ 16 / 17) (by norm_num) 5).mul_left (2 * C * 3 ^ 5)
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hg
        have hsub : m + 2 - 2 = m := by omega
        rw [hsub]
        have hle : ((m + 2 + 1 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hp : ((m + 2 + 1 : ℕ) : ℝ) ^ 5 ≤ 3 ^ 5 * ((m + 1 : ℕ) : ℝ) ^ 5 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 5
        calc 2 * C * ((m + 2 + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ m
            ≤ 2 * C * (3 ^ 5 * ((m + 1 : ℕ) : ℝ) ^ 5) * (16 / 17 : ℝ) ^ m := by gcongr
          _ = 2 * C * 3 ^ 5 * (((m + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ m) := by ring
      refine Summable.of_norm_bounded hs fun n => (hterm_norm n).trans ?_
      have hi_bd : |zqPsiIdx i n| ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [zqPsiIdx, hi0, ↓reduceIte]; exact abs_psiConst_poly_bound n
      have hj_bd := hCbd n
      calc ((n + 1 : ℕ) : ℝ) * |zqPsiIdx i n| * |zqPsiIdx j n|
          ≤ ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) ^ 2) *
              (C * ((n + 1 : ℕ) : ℝ) ^ 2 * (16 / 17 : ℝ) ^ (n - 2)) := by gcongr
        _ = 2 * C * ((n + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ (n - 2) := by ring
  · have hexp_i : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |zqPsiIdx i n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2 * (16 / 17 : ℝ) ^ (n - 2) := by
      refine ⟨6 * 16 ^ 2 + 6 * 16 + 6, by positivity, fun n => ?_⟩
      have h1617 : (16 : ℝ) / (1 + 16) = 16 / 17 := by norm_num
      rw [← h1617]
      unfold zqPsiIdx
      simp only [hi0, ↓reduceIte]
      split_ifs with h1 h2
      · simpa [psiP] using abs_psiP_le 0 (by omega) (zqLam_pos _) (zqLam_le_16 _) n
      · simpa [psiP] using abs_psiP_le 1 (by omega) (zqLam_pos _) (zqLam_le_16 _) n
      · simpa [psiP] using abs_psiP_le 2 (by omega) (zqLam_pos _) (zqLam_le_16 _) n
    have hj_poly : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, |zqPsiIdx j n| ≤ D * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      refine ⟨6 * 16 ^ 2 + 6 * 16 + 6, by positivity, fun n => ?_⟩
      unfold zqPsiIdx
      split_ifs with h0 h1 h2
      · exact (abs_psiConst_poly_bound n).trans (by nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])
      · exact (abs_psiP_le 0 (by omega) (zqLam_pos _) (zqLam_le_16 _) n).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      · exact (abs_psiP_le 1 (by omega) (zqLam_pos _) (zqLam_le_16 _) n).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      · exact (abs_psiP_le 2 (by omega) (zqLam_pos _) (zqLam_le_16 _) n).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    obtain ⟨C, hC0, hCbd⟩ := hexp_i
    obtain ⟨D, hD0, hDbd⟩ := hj_poly
    have hs : Summable (fun n : ℕ => (C * D) * ((n + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ (n - 2)) := by
      rw [← summable_nat_add_iff 2]
      have hg := (summable_poly_mul_geom (by norm_num : (0 : ℝ) ≤ 16 / 17) (by norm_num) 5).mul_left (C * D * 3 ^ 5)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hg
      have hsub : m + 2 - 2 = m := by omega
      rw [hsub]
      have hle : ((m + 2 + 1 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hp : ((m + 2 + 1 : ℕ) : ℝ) ^ 5 ≤ 3 ^ 5 * ((m + 1 : ℕ) : ℝ) ^ 5 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 5
      calc C * D * ((m + 2 + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ m
          ≤ C * D * (3 ^ 5 * ((m + 1 : ℕ) : ℝ) ^ 5) * (16 / 17 : ℝ) ^ m := by gcongr
        _ = C * D * 3 ^ 5 * (((m + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ m) := by ring
    refine Summable.of_norm_bounded hs fun n => (hterm_norm n).trans ?_
    have hi_bd := hCbd n
    have hj_bd := hDbd n
    calc ((n + 1 : ℕ) : ℝ) * |zqPsiIdx i n| * |zqPsiIdx j n|
        ≤ ((n + 1 : ℕ) : ℝ) * (C * ((n + 1 : ℕ) : ℝ) ^ 2 * (16 / 17 : ℝ) ^ (n - 2)) *
            (D * ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ = C * D * ((n + 1 : ℕ) : ℝ) ^ 5 * (16 / 17 : ℝ) ^ (n - 2) := by ring

lemma zqCoeff_mul_star_expand (cf cg : Fin 28 → ℂ) (n : ℕ) (w : ℂ) :
    ((n + 1 : ℕ) : ℂ) * zqCoeff cf n * star (zqCoeff cg n) * (w * ((‖w‖ : ℂ) ^ (2 * n))) =
      ∑ a : Fin 28, ∑ b : Fin 28,
        cf a * star (cg b) *
          ((((((n + 1 : ℕ) : ℝ) * zqPsiIdx a n * zqPsiIdx b n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) := by
  unfold zqCoeff
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

theorem bivariate_zqPhi_kernel (cf cg : Fin 28 → ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ z₁ : ℂ, ∫ z₂ : ℂ,
      zqPhi cf z₁ * star (zqPhi cg (star w * z₁ + (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ) * z₂))
      ∂cplxGauss ∂cplxGauss =
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * zqCoeff cf n * star (zqCoeff cg n) * (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  let Z₂ : ℂ × ℂ → ℂ := fun p => star w * p.1 + (σ : ℂ) * p.2
  let ν : Measure (ℂ × ℂ) := cplxGauss.prod cplxGauss
  have hint_pair : ∀ i j : Fin 28,
      Integrable (fun p : ℂ × ℂ => cf i * star (cg j) * (zqBasisIdx i p.1 * star (zqBasisIdx j (Z₂ p)))) ν :=
    fun i j => (integrable_bivariate_of_poly_bound hw (zqBasisIdx i) (zqBasisIdx j)
      (measurable_zqBasisIdx i) (measurable_zqBasisIdx j)
      (norm_zqBasisIdx_le i) (norm_zqBasisIdx_le j)).const_mul _
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℂ × ℂ → ℂ),
      (∀ a ∈ s, Integrable (f a) ν) →
      Integrable (fun p => ∑ a ∈ s, f a p) ν ∧ ∫ p, (∑ a ∈ s, f a p) ∂ν = ∑ a ∈ s, ∫ p, f a p ∂ν := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have ⟨hfs_int, hfs_eq⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hfun : (fun p => ∑ b ∈ insert a s, f b p) = fun p => f a p + ∑ b ∈ s, f b p := by
        ext p; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨hfa.add hfs_int, (integral_add hfa hfs_int).trans (by rw [hfs_eq])⟩
  have hexpand : ∀ p : ℂ × ℂ,
      zqPhi cf p.1 * star (zqPhi cg (Z₂ p)) =
        ∑ i : Fin 28, ∑ j : Fin 28, cf i * star (cg j) * (zqBasisIdx i p.1 * star (zqBasisIdx j (Z₂ p))) := by
    intro p
    unfold zqPhi
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul]; ring
  have hinner_int : ∀ i : Fin 28,
      Integrable (fun p : ℂ × ℂ => ∑ j : Fin 28, cf i * star (cg j) * (zqBasisIdx i p.1 * star (zqBasisIdx j (Z₂ p)))) ν ∧
      ∫ p : ℂ × ℂ, (∑ j : Fin 28, cf i * star (cg j) * (zqBasisIdx i p.1 * star (zqBasisIdx j (Z₂ p)))) ∂ν =
        ∑ j : Fin 28, ∫ p : ℂ × ℂ, cf i * star (cg j) * (zqBasisIdx i p.1 * star (zqBasisIdx j (Z₂ p))) ∂ν :=
    fun i => hint_sum Finset.univ _ fun j _ => hint_pair i j
  have houter := hint_sum Finset.univ _ fun i _ => (hinner_int i).1
  have hprod_int : Integrable (fun p : ℂ × ℂ => zqPhi cf p.1 * star (zqPhi cg (Z₂ p))) ν :=
    houter.1.congr (Filter.Eventually.of_forall fun p => (hexpand p).symm)
  rw [← integral_prod _ hprod_int]
  have h1 : ∫ p : ℂ × ℂ, zqPhi cf p.1 * star (zqPhi cg (Z₂ p)) ∂ν =
      ∑ i : Fin 28, ∑ j : Fin 28,
        cf i * star (cg j) *
          ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))) := by
    have hcongr : ∫ p : ℂ × ℂ, zqPhi cf p.1 * star (zqPhi cg (Z₂ p)) ∂ν =
        ∫ p : ℂ × ℂ, (∑ i : Fin 28, ∑ j : Fin 28,
          cf i * star (cg j) * (zqBasisIdx i p.1 * star (zqBasisIdx j (Z₂ p)))) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hexpand)
    rw [hcongr, houter.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hinner_int i).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_prod _ (integrable_bivariate_of_poly_bound hw (zqBasisIdx i) (zqBasisIdx j)
      (measurable_zqBasisIdx i) (measurable_zqBasisIdx j) (norm_zqBasisIdx_le i) (norm_zqBasisIdx_le j)),
      bivariate_zqIdx_kernel i j hw]
  rw [h1]
  have hsum_ij : ∀ i j : Fin 28,
      Summable (fun n : ℕ => cf i * star (cg j) *
        ((((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n))))) :=
    fun i j => (summable_zqIdx_pair i j hw).mul_left _
  have hswap1 : ∀ i : Fin 28,
      (∑ j : Fin 28, cf i * star (cg j) *
        ∑' n : ℕ, (((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) =
      ∑' n : ℕ, ∑ j : Fin 28, cf i * star (cg j) *
        ((((((n + 1 : ℕ) : ℝ) * zqPsiIdx i n * zqPsiIdx j n) : ℝ) : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * n)))) := by
    intro i
    simp_rw [← tsum_mul_left]
    rw [Summable.tsum_finsetSum fun j _ => hsum_ij i j]
  simp_rw [hswap1]
  rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsum_ij i j]
  refine tsum_congr fun n => (zqCoeff_mul_star_expand cf cg n w).symm

theorem zeroQuad_branch_bound {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : BilinearBound m n A M)
    (cf cg : Fin 28 → ℂ)
    (hcf : ∀ t : ℝ, 0 ≤ t → ‖zqRadial cf t‖ ≤ 1)
    (hcg : ∀ t : ℝ, 0 ≤ t → ‖zqRadial cg t‖ ≤ 1)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ‖∑ i : Fin m, ∑ j : Fin n,
      A i j * (∑' r : ℕ, (zqSeriesCoeff cf cg r : ℂ) *
        (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M := by
  obtain ⟨U, V, hU, hV, hUV⟩ := embed_unit_vectors_ge_two u v hu hv
  have hM1 : ‖∑ i : Fin m, ∑ j : Fin n,
      A i j * ∫ z : EuclideanSpace ℂ (Fin (d + 2)),
        zqPhi cf (inner ℂ (U i) z) * star (zqPhi cg (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2)‖ ≤ M :=
    bilinear_expect_norm_le_M A M hA U V (zqPhi cf) (zqPhi cg)
      (measurable_zqPhi cf) (measurable_zqPhi cg) (norm_zqPhi_le_one hcf) (norm_zqPhi_le_one hcg)
  have hM2 : ‖∑ i : Fin m, ∑ j : Fin n,
      A i j * ∫ z : EuclideanSpace ℂ (Fin (d + 2)),
        zqPhi cg (inner ℂ (U i) z) * star (zqPhi cf (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2)‖ ≤ M :=
    bilinear_expect_norm_le_M A M hA U V (zqPhi cg) (zqPhi cf)
      (measurable_zqPhi cg) (measurable_zqPhi cf) (norm_zqPhi_le_one hcg) (norm_zqPhi_le_one hcf)
  have hterm : ∀ i j,
      (∑' r : ℕ, (zqSeriesCoeff cf cg r : ℂ) *
        (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) =
      ((1 / 2 : ℝ) : ℂ) *
        ((∫ z : EuclideanSpace ℂ (Fin (d + 2)),
            zqPhi cf (inner ℂ (U i) z) * star (zqPhi cg (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2)) +
         (∫ z : EuclideanSpace ℂ (Fin (d + 2)),
            zqPhi cg (inner ℂ (U i) z) * star (zqPhi cf (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2))) := by
    intro i j
    have hw_le : ‖inner ℂ (U i) (V j)‖ ≤ 1 := by
      calc ‖inner ℂ (U i) (V j)‖ ≤ ‖U i‖ * ‖V j‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hU i, hV j, mul_one]
    have hprod_int : ∀ (c1 c2 : Fin 28 → ℂ),
        (∀ t ≥ 0, ‖zqRadial c1 t‖ ≤ 1) → (∀ t ≥ 0, ‖zqRadial c2 t‖ ≤ 1) →
        Integrable (fun p : ℂ × ℂ => zqPhi c1 p.1 * star (zqPhi c2
          (star (inner ℂ (U i) (V j)) * p.1 + (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2)))
          (cplxGauss.prod cplxGauss) := by
      intro c1 c2 hc1 hc2
      have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => zqPhi c1 p.1 * star (zqPhi c2
          (star (inner ℂ (U i) (V j)) * p.1 + (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2)))
          (cplxGauss.prod cplxGauss) :=
        ((measurable_zqPhi c1 |>.comp measurable_fst).mul
          (Complex.continuous_conj.measurable.comp ((measurable_zqPhi c2).comp (by fun_prop)))).aestronglyMeasurable
      refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun p => ?_)
      let z2 : ℂ := star (inner ℂ (U i) (V j)) * p.1 + (Real.sqrt (1 - ‖inner ℂ (U i) (V j)‖ ^ 2) : ℂ) * p.2
      change ‖zqPhi c1 p.1 * star (zqPhi c2 z2)‖ ≤ 1
      rw [norm_mul, norm_star]
      nlinarith [norm_zqPhi_le_one hc1 p.1, norm_zqPhi_le_one hc2 z2,
        norm_nonneg (zqPhi c1 p.1), norm_nonneg (zqPhi c2 z2)]
    have hF_meas : ∀ c1 c2 : Fin 28 → ℂ,
        Measurable (Function.uncurry fun a b : ℂ => zqPhi c1 a * star (zqPhi c2 b)) := fun c1 c2 =>
      ((measurable_zqPhi c1).comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp ((measurable_zqPhi c2).comp measurable_snd))
    rw [integral_cplxGaussPi_unit_pair (by omega) (U i) (V j) (hU i) (hV j)
        (fun a b => zqPhi cf a * star (zqPhi cg b)) (hF_meas cf cg) (hprod_int cf cg hcf hcg),
      integral_cplxGaussPi_unit_pair (by omega) (U i) (V j) (hU i) (hV j)
        (fun a b => zqPhi cg a * star (zqPhi cf b)) (hF_meas cg cf) (hprod_int cg cf hcg hcf),
      bivariate_zqPhi_kernel cf cg hw_le, bivariate_zqPhi_kernel cg cf hw_le, hUV i j]
    have hs1 : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℂ) * zqCoeff cf r * star (zqCoeff cg r) *
        (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) := by
      have hw' : ‖inner ℂ (u i) (v j)‖ ≤ 1 := by rw [← hUV i j]; exact hw_le
      have hss := summable_sum (s := Finset.univ) fun a (_ : a ∈ (Finset.univ : Finset (Fin 28))) =>
        summable_sum (s := Finset.univ) fun b (_ : b ∈ (Finset.univ : Finset (Fin 28))) =>
          (summable_zqIdx_pair a b hw').mul_left (cf a * star (cg b))
      exact hss.congr fun r => (zqCoeff_mul_star_expand cf cg r (inner ℂ (u i) (v j))).symm
    have hs2 : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℂ) * zqCoeff cg r * star (zqCoeff cf r) *
        (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) := by
      have hw' : ‖inner ℂ (u i) (v j)‖ ≤ 1 := by rw [← hUV i j]; exact hw_le
      have hss := summable_sum (s := Finset.univ) fun a (_ : a ∈ (Finset.univ : Finset (Fin 28))) =>
        summable_sum (s := Finset.univ) fun b (_ : b ∈ (Finset.univ : Finset (Fin 28))) =>
          (summable_zqIdx_pair a b hw').mul_left (cg a * star (cf b))
      exact hss.congr fun r => (zqCoeff_mul_star_expand cg cf r (inner ℂ (u i) (v j))).symm
    rw [← hs1.tsum_add hs2, ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    unfold zqSeriesCoeff
    have hre : (zqCoeff cf r * star (zqCoeff cg r) + zqCoeff cg r * star (zqCoeff cf r)) =
        2 * ((zqCoeff cf r * star (zqCoeff cg r)).re : ℂ) := by
      have hconj : zqCoeff cg r * star (zqCoeff cf r) = star (zqCoeff cf r * star (zqCoeff cg r)) := by
        simp [star_mul]
      rw [hconj, Complex.star_def, Complex.add_conj]
      push_cast; rfl
    push_cast
    linear_combination -(((r : ℂ) + 1) * (inner ℂ (u i) (v j) * (‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)) / 2) * hre
  have hsum_eq :
      (∑ i : Fin m, ∑ j : Fin n,
        A i j * (∑' r : ℕ, (zqSeriesCoeff cf cg r : ℂ) *
          (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))) =
      ((1 / 2 : ℝ) : ℂ) *
        ((∑ i : Fin m, ∑ j : Fin n,
            A i j * ∫ z : EuclideanSpace ℂ (Fin (d + 2)),
              zqPhi cf (inner ℂ (U i) z) * star (zqPhi cg (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2)) +
         (∑ i : Fin m, ∑ j : Fin n,
            A i j * ∫ z : EuclideanSpace ℂ (Fin (d + 2)),
              zqPhi cg (inner ℂ (U i) z) * star (zqPhi cf (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2))) := by
    simp_rw [hterm]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have htri := norm_add_le
    (∑ i : Fin m, ∑ j : Fin n,
      A i j * ∫ z : EuclideanSpace ℂ (Fin (d + 2)),
        zqPhi cf (inner ℂ (U i) z) * star (zqPhi cg (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2))
    (∑ i : Fin m, ∑ j : Fin n,
      A i j * ∫ z : EuclideanSpace ℂ (Fin (d + 2)),
        zqPhi cg (inner ℂ (U i) z) * star (zqPhi cf (inner ℂ (V j) z)) ∂cplxGaussPi (d + 2))
  linarith

theorem tsum_le_of_ratio_decay {f : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf0 : ∀ m : ℕ, 0 ≤ f m) (hstep : ∀ m : ℕ, f (m + 1) ≤ ρ * f m) :
    Summable f ∧ (∑' m : ℕ, f m) ≤ f 0 / (1 - ρ) := by
  have hle : ∀ m : ℕ, f m ≤ f 0 * ρ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      calc f (k + 1) ≤ ρ * f k := hstep k
        _ ≤ ρ * (f 0 * ρ ^ k) := mul_le_mul_of_nonneg_left ih hρ0
        _ = f 0 * ρ ^ (k + 1) := by rw [pow_succ]; ring
  have hgeom : HasSum (fun m : ℕ => f 0 * ρ ^ m) (f 0 * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (f 0)
  have hsum : Summable f := Summable.of_nonneg_of_le hf0 hle hgeom.summable
  refine ⟨hsum, ?_⟩
  rw [div_eq_mul_inv, ← hgeom.tsum_eq]
  exact hsum.tsum_le_tsum hle hgeom.summable

end ComplexGrothendieckUB
