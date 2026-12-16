module

public import ComplexGrothendieckUB.GaussianUnitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ComplexGrothendieckUB.MasterCertCheck


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ENNReal) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) = (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  change ∫⁻ a, (e ⁻¹' s).indicator f a ∂μ = ∫⁻ a, s.indicator (f ∘ e.symm) a ∂Measure.map e μ
  rw [lintegral_map ((hf.comp e.symm.measurable).indicator hs) e.measurable]
  refine lintegral_congr fun x => ?_
  by_cases hx : e x ∈ s <;> simp [Set.indicator, hx]

private lemma eq_of_map_equiv_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ ν : Measure α} (h : Measure.map e μ = Measure.map e ν) : μ = ν := by
  have h1 := congrArg (Measure.map e.symm) h
  simpa [Measure.map_map e.symm.measurable e.measurable] using h1

noncomputable def toRealPi (d : ℕ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) :=
  { toFun := fun z => WithLp.toLp 2 fun p : Fin d × Fin 2 =>
      if p.2 = 0 then (z p.1).re else (z p.1).im
    invFun := fun x => WithLp.toLp 2 fun k : Fin d =>
      ((x (k, 0) : ℝ) : ℂ) + ((x (k, 1) : ℝ) : ℂ) * Complex.I
    left_inv := fun z => by
      ext k; apply Complex.ext <;> simp
    right_inv := fun x => by
      ext ⟨k, j⟩
      fin_cases j <;> simp
    map_add' := fun z w => by
      ext ⟨k, j⟩
      fin_cases j <;> simp
    map_smul' := fun r z => by
      ext ⟨k, j⟩
      fin_cases j <;> simp
    norm_map' := fun z => by
      change ‖WithLp.toLp 2 (fun p : Fin d × Fin 2 =>
        if p.2 = 0 then (z p.1).re else (z p.1).im)‖ = ‖z‖
      have hsq : ‖WithLp.toLp 2 (fun p : Fin d × Fin 2 =>
          if p.2 = 0 then (z p.1).re else (z p.1).im)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 (fun p : Fin d × Fin 2 =>
        if p.2 = 0 then (z p.1).re else (z p.1).im))] }

noncomputable def realPiGaussDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d × Fin 2)) : ENNReal :=
  ENNReal.ofReal ((Real.pi⁻¹) ^ d * Real.exp (-‖x‖ ^ 2))

private lemma measurable_realPiGaussDensity (d : ℕ) : Measurable (realPiGaussDensity d) := by
  unfold realPiGaussDensity; fun_prop

noncomputable def cplxGaussPi (d : ℕ) : Measure (EuclideanSpace ℂ (Fin d)) :=
  Measure.map (toRealPi d).symm (volume.withDensity (realPiGaussDensity d))

theorem measurePreserving_unitary {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    MeasurePreserving U (cplxGaussPi d) (cplxGaussPi d) := by
  let U_real : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }
  let V : EuclideanSpace ℝ (Fin d × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 2) :=
    ((toRealPi d).symm.trans U_real).trans (toRealPi d)
  have hV_vol : MeasurePreserving V volume volume := V.measurePreserving
  have hV_dens : MeasurePreserving V (volume.withDensity (realPiGaussDensity d))
      (volume.withDensity (realPiGaussDensity d)) := by
    refine ⟨V.continuous.measurable, ?_⟩
    have hmap := map_withDensity_equiv V.toHomeomorph.toMeasurableEquiv volume
      (realPiGaussDensity d) (measurable_realPiGaussDensity d)
    change Measure.map V (volume.withDensity (realPiGaussDensity d)) =
      (Measure.map V volume).withDensity (fun y => realPiGaussDensity d (V.symm y)) at hmap
    rw [hmap, hV_vol.map_eq]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [realPiGaussDensity, V.symm.norm_map]
  have hcomm : (U : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d)) ∘ (toRealPi d).symm =
      (toRealPi d).symm ∘ V := by
    ext x k
    change (U ((toRealPi d).symm x)) k = ((toRealPi d).symm (V x)) k
    simp only [V, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  refine ⟨U.continuous.measurable, ?_⟩
  unfold cplxGaussPi
  rw [Measure.map_map U.continuous.measurable (toRealPi d).symm.continuous.measurable,
    hcomm, ← Measure.map_map (toRealPi d).symm.continuous.measurable V.continuous.measurable,
    hV_dens.map_eq]

private lemma pi_withDensity_fin : ∀ (n : ℕ) (g : ℝ → ENNReal) (_hg : Measurable g)
    [SigmaFinite ((volume : Measure ℝ).withDensity g)],
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).withDensity g)) =
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).withDensity (fun y => ∏ i : Fin n, g (y i))
  | 0, g, _, _ => by
      refine Measure.pi_eq fun s _ => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi fun i => Fin.elim0 i)]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, setLIntegral_const, one_mul,
        Measure.pi_pi]
  | n + 1, g, hg, _ => by
      have ih := pi_withDensity_fin n g hg
      have hsucc_eq : ∀ (μ : Measure ℝ) [SigmaFinite μ],
          Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
            (Measure.pi fun _ : Fin (n + 1) => μ) =
            μ.prod (Measure.pi fun _ : Fin n => μ) :=
        fun μ _ => (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).map_eq
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      refine eq_of_map_equiv_eq e ?_
      rw [hsucc_eq ((volume : Measure ℝ).withDensity g), ih]
      have hmeas_prod : Measurable (fun y : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), g (y i)) :=
        Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
      rw [map_withDensity_equiv e _ _ hmeas_prod, hsucc_eq volume]
      have : SigmaFinite ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
          fun y => ∏ j, g (y j)) := by
        rw [← ih]; infer_instance
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [withDensity_apply _ hs, withDensity_apply _ ht,
        withDensity_apply _ (hs.prod ht)]
      have hmeas_tail : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, g (y j)) :=
        Finset.measurable_prod _ fun j _ => hg.comp (measurable_pi_apply j)
      rw [← Measure.prod_restrict s t, ← lintegral_prod_mul hg.aemeasurable hmeas_tail.aemeasurable]
      refine lintegral_congr fun p => ?_
      have hprod : ∏ i : Fin (n + 1), g (e.symm p i) = g p.1 * ∏ j : Fin n, g (p.2 j) := by
        rw [Fin.prod_univ_succ]
        simp [e]
      exact hprod

theorem map_equiv_cplxGaussPi (d : ℕ) :
    Measure.map (WithLp.equiv 2 (Fin d → ℂ)) (cplxGaussPi d) =
      Measure.pi (fun _ : Fin d => cplxGauss) := by
  let g1 : ℝ → ENNReal := fun x => ENNReal.ofReal ((1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2))
  have hg1_meas : Measurable g1 := by unfold g1; fun_prop
  have hrg_eq : realGaussHalf = (volume : Measure ℝ).withDensity g1 := by
    unfold realGaussHalf g1
    ext s hs
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hsig_g1 : SigmaFinite ((volume : Measure ℝ).withDensity g1) := by
    rw [← hrg_eq]; infer_instance
  let eFin : Fin d × Fin 2 ≃ Fin (d * 2) := finProdFinEquiv
  let eL2 : EuclideanSpace ℝ (Fin d × Fin 2) ≃ᵐ (Fin (d * 2) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d × Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eFin)
  have hL2_vol : Measure.map eL2 (volume : Measure (EuclideanSpace ℝ (Fin d × Fin 2))) =
      Measure.pi (fun _ : Fin (d * 2) => (volume : Measure ℝ)) := by
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d × Fin 2)).map_eq
    have h2 := (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (d * 2) => (volume : Measure ℝ)) eFin).map_eq
    unfold eL2
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map (by fun_prop) (by fun_prop), h1]
    exact h2
  have hL2_dens : Measure.map eL2 (volume.withDensity (realPiGaussDensity d)) =
      Measure.pi (fun _ : Fin (d * 2) => realGaussHalf) := by
    rw [map_withDensity_equiv eL2 _ _ (measurable_realPiGaussDensity d), hL2_vol]
    have hpi := pi_withDensity_fin (d * 2) g1 hg1_meas
    simp_rw [hrg_eq]
    rw [hpi]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hdens_prod : realPiGaussDensity d (eL2.symm y) = ∏ i : Fin (d * 2), g1 (y i) := by
      unfold realPiGaussDensity g1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
      congr 1
      have hpi_pow : (1 / Real.sqrt Real.pi) ^ (d * 2) = (Real.pi⁻¹) ^ d := by
        rw [mul_comm, pow_mul, one_div_pow, Real.sq_sqrt Real.pi_pos.le, one_div]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, hpi_pow]
      congr 2
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv eFin _ _ fun p => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hp : eL2.symm y p = y (eFin p) := rfl
      rw [hp]
    exact hdens_prod
  let eFlat : (Fin (d * 2) → ℝ) ≃ᵐ (Fin d → ℝ × ℝ) :=
    { toFun := fun f k => (f (eFin (k, 0)), f (eFin (k, 1)))
      invFun := fun y i => if (eFin.symm i).2 = 0 then (y (eFin.symm i).1).1 else (y (eFin.symm i).1).2
      left_inv := fun f => by
        ext i
        rcases h : eFin.symm i with ⟨k, j⟩
        have hi : eFin (k, j) = i := by rw [← h, eFin.apply_symm_apply]
        fin_cases j <;> simp [← hi]
      right_inv := fun y => by
        ext k <;> simp
      measurable_toFun := measurable_pi_iff.mpr fun k =>
        (measurable_pi_apply (eFin (k, 0))).prodMk (measurable_pi_apply (eFin (k, 1)))
      measurable_invFun := measurable_pi_iff.mpr fun i => by
        change Measurable (fun y : Fin d → ℝ × ℝ =>
          if (eFin.symm i).2 = 0 then (y (eFin.symm i).1).1 else (y (eFin.symm i).1).2)
        by_cases h0 : (eFin.symm i).2 = 0
        · simp only [h0, ↓reduceIte]; exact measurable_fst.comp (measurable_pi_apply _)
        · simp only [h0, ↓reduceIte]; exact measurable_snd.comp (measurable_pi_apply _) }
  have hFlat_map : Measure.map eFlat (Measure.pi (fun _ : Fin (d * 2) => realGaussHalf)) =
      Measure.pi (fun _ : Fin d => realGaussHalf.prod realGaussHalf) := by
    refine eq_of_map_equiv_eq eFlat.symm ?_
    rw [Measure.map_map eFlat.symm.measurable eFlat.measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply eFlat.symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : eFlat.symm ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun k : Fin d => t (eFin (k, 0)) ×ˢ t (eFin (k, 1))) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h k
        exact ⟨by simpa [eFlat] using h (eFin (k, 0)), by simpa [eFlat] using h (eFin (k, 1))⟩
      · intro h i
        obtain ⟨⟨k, j⟩, rfl⟩ := eFin.surjective i
        fin_cases j
        · simpa [eFlat] using (h k).1
        · simpa [eFlat] using (h k).2
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.prod_prod]
    rw [← Fintype.prod_equiv eFin (fun p : Fin d × Fin 2 => realGaussHalf (t (eFin p)))
      (fun i : Fin (d * 2) => realGaussHalf (t i)) (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_two]
  let e2 : (Fin d → ℝ × ℝ) ≃ᵐ (Fin d → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ =>
      { toFun := realProdToComplex
        invFun := fun z => (z.re, z.im)
        left_inv := fun ⟨x, y⟩ => by simp [realProdToComplex]
        right_inv := fun z => by apply Complex.ext <;> simp [realProdToComplex]
        measurable_toFun := measurable_realProdToComplex
        measurable_invFun := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable }
  have h2_map : Measure.map e2 (Measure.pi (fun _ : Fin d => realGaussHalf.prod realGaussHalf)) =
      Measure.pi (fun _ : Fin d => cplxGauss) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e2.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e2 ⁻¹' Set.univ.pi s = Set.univ.pi (fun k => realProdToComplex ⁻¹' s k) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [cplxGauss, Measure.map_apply measurable_realProdToComplex (hs k)]
  have hcomp : (WithLp.equiv 2 (Fin d → ℂ)) ∘ (toRealPi d).symm = e2 ∘ eFlat ∘ eL2 := by
    ext x k
    change (((x (k, 0) : ℝ) : ℂ) + ((x (k, 1) : ℝ) : ℂ) * Complex.I) =
      realProdToComplex (eL2 x (eFin (k, 0)), eL2 x (eFin (k, 1)))
    have hL2_apply : ∀ p : Fin d × Fin 2, eL2 x (eFin p) = x p := fun p => by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin d × Fin 2) => v p) (eL2.symm_apply_apply x)
      exact h
    rw [hL2_apply (k, 0), hL2_apply (k, 1), realProdToComplex]
  have hmeas_Lp : Measurable (WithLp.equiv 2 (Fin d → ℂ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm.measurable
  unfold cplxGaussPi
  rw [Measure.map_map hmeas_Lp (toRealPi d).symm.continuous.measurable, hcomp,
    ← Measure.map_map e2.measurable (eFlat.measurable.comp eL2.measurable),
    ← Measure.map_map eFlat.measurable eL2.measurable, hL2_dens, hFlat_map, h2_map]

instance isProbabilityMeasure_cplxGaussPi (d : ℕ) : IsProbabilityMeasure (cplxGaussPi d) := by
  constructor
  have hmeas_Lp : Measurable (WithLp.equiv 2 (Fin d → ℂ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm.measurable
  have h := congrArg (fun μ => μ Set.univ) (map_equiv_cplxGaussPi d)
  rw [Measure.map_apply hmeas_Lp MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

theorem map_first_two_cplxGaussPi {d : ℕ} (hd : 2 ≤ d) :
    Measure.map (fun z : EuclideanSpace ℂ (Fin d) => (z ⟨0, by omega⟩, z ⟨1, by omega⟩))
      (cplxGaussPi d) = cplxGauss.prod cplxGauss := by
  let proj : (Fin d → ℂ) → ℂ × ℂ := fun y => (y ⟨0, by omega⟩, y ⟨1, by omega⟩)
  have hproj_meas : Measurable proj :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmeas_Lp : Measurable (WithLp.equiv 2 (Fin d → ℂ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm.measurable
  have hcomp : (fun z : EuclideanSpace ℂ (Fin d) => (z ⟨0, by omega⟩, z ⟨1, by omega⟩)) =
      proj ∘ (WithLp.equiv 2 (Fin d → ℂ)) := rfl
  rw [hcomp, ← Measure.map_map hproj_meas hmeas_Lp, map_equiv_cplxGaussPi d]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply hproj_meas (hs.prod ht), Measure.prod_prod]
  let S : Fin d → Set ℂ := fun k =>
    if k.val = 0 then s else if k.val = 1 then t else Set.univ
  have hpre : proj ⁻¹' (s ×ˢ t) = Set.univ.pi S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, proj, Set.mem_pi, Set.mem_univ, forall_true_left, S]
    constructor
    · rintro ⟨h0, h1⟩ k
      by_cases hk0 : k.val = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simp [h0]
      · by_cases hk1 : k.val = 1
        · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]; simp [h1]
        · simp [hk0, hk1]
    · intro h
      exact ⟨by simpa using h ⟨0, by omega⟩, by simpa using h ⟨1, by omega⟩⟩
  rw [hpre, Measure.pi_pi]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  rw [← Finset.mul_prod_erase Finset.univ (fun k => cplxGauss (S k)) (Finset.mem_univ i0)]
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i0) (fun k => cplxGauss (S k)) hi1_mem]
  have hrest : ∏ x ∈ (Finset.univ.erase i0).erase i1, cplxGauss (S x) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    have hk0 : k.val ≠ 0 := fun h => hk.2.1 (Fin.ext h)
    have hk1 : k.val ≠ 1 := fun h => hk.1 (Fin.ext h)
    simp [S, hk0, hk1, measure_univ]
  rw [hrest, mul_one]
  simp [S, i0, i1]

theorem exists_unitary_two_vectors {d : ℕ} (hd : 2 ≤ d)
    (u v : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let w : ℂ := inner ℂ u v
    let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
    ∃ U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d),
      ∀ z : EuclideanSpace ℂ (Fin d),
        inner ℂ u z = U z ⟨0, by omega⟩ ∧
        inner ℂ v z = star w * U z ⟨0, by omega⟩ + (σ : ℂ) * U z ⟨1, by omega⟩ := by
  intro w σ
  have hw_le : ‖w‖ ≤ 1 := by
    calc ‖inner ℂ u v‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  have h1mw : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  let r : EuclideanSpace ℂ (Fin d) := v - w • u
  have hur : inner ℂ u r = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp [w]
  have hr_norm_sq : ‖r‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
    have hpyth : ‖w • u + r‖ ^ 2 = ‖w • u‖ ^ 2 + ‖r‖ ^ 2 := by
      have horth : inner ℂ (w • u) r = 0 := by rw [inner_smul_left, hur, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w • u) r horth
      linarith
    have hv_eq : w • u + r = v := by simp [r]
    rw [hv_eq, hv, norm_smul, hu, mul_one] at hpyth
    linarith
  have hr_norm : ‖r‖ = σ := by
    have hsq : ‖r‖ ^ 2 = σ ^ 2 := by rw [hr_norm_sq, Real.sq_sqrt h1mw]
    nlinarith [norm_nonneg r, Real.sqrt_nonneg (1 - ‖w‖ ^ 2)]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by
    simp [finrank_euclideanSpace]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  by_cases hr0 : r = 0
  · have hσ0 : σ = 0 := by rw [← hr_norm, hr0, norm_zero]
    have hv_eq : v = w • u := sub_eq_zero.mp hr0
    let s : Set (Fin d) := {i0}
    let f : Fin d → EuclideanSpace ℂ (Fin d) := fun _ => u
    have hf : Orthonormal ℂ (s.domRestrict f) := by
      rw [orthonormal_iff_ite]
      intro a b
      have ha : a.1 = i0 := Set.mem_singleton_iff.mp a.2
      have hb : b.1 = i0 := Set.mem_singleton_iff.mp b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab
      simp [f, inner_self_eq_norm_sq_to_K, hu]
    obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq hcard
    refine ⟨b.repr, fun z => ?_⟩
    have hb0 : b i0 = u := hb i0 (Set.mem_singleton i0)
    have hz0 : inner ℂ u z = b.repr z i0 := by rw [← hb0, b.repr_apply_apply]
    refine ⟨hz0, ?_⟩
    rw [hv_eq, hσ0, Complex.ofReal_zero, zero_mul, add_zero, inner_smul_left, hz0]
    simp [i0]
  · have hσ_pos : 0 < σ := by rw [← hr_norm]; exact norm_pos_iff.mpr hr0
    let e1 : EuclideanSpace ℂ (Fin d) := ((σ⁻¹ : ℝ) : ℂ) • r
    have he1_norm : ‖e1‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), hr_norm,
        inv_mul_cancel₀ hσ_pos.ne']
    have hue1 : inner ℂ u e1 = 0 := by
      change inner ℂ u (((σ⁻¹ : ℝ) : ℂ) • r) = 0
      rw [inner_smul_right, hur, mul_zero]
    let s : Set (Fin d) := {i0, i1}
    let f : Fin d → EuclideanSpace ℂ (Fin d) := fun x => if x = i0 then u else e1
    have hf : Orthonormal ℂ (s.domRestrict f) := by
      rw [orthonormal_iff_ite]
      intro a b
      have ha : a.1 = i0 ∨ a.1 = i1 := by
        rcases a.2 with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      have hb : b.1 = i0 ∨ b.1 = i1 := by
        rcases b.2 with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab; simp [f, ha, inner_self_eq_norm_sq_to_K, hu]
      · have hab : a ≠ b := fun h => hi01 (ha.symm.trans ((congrArg Subtype.val h).trans hb))
        simp [hab, f, ha, hb, hi01.symm, hue1]
      · have hab : a ≠ b := fun h => hi01 (hb.symm.trans ((congrArg Subtype.val h).symm.trans ha))
        have he1u : inner ℂ e1 u = 0 := by rw [← inner_conj_symm, hue1, map_zero]
        simp [hab, f, ha, hb, hi01.symm, he1u]
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab; simp [f, ha, hi01.symm, inner_self_eq_norm_sq_to_K, he1_norm]
    obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq hcard
    refine ⟨b.repr, fun z => ?_⟩
    have hb0 : b i0 = u := by simpa [f] using hb i0 (by simp [s])
    have hb1 : b i1 = e1 := by simpa [f, hi01.symm] using hb i1 (by simp [s])
    have hz0 : inner ℂ u z = b.repr z i0 := by rw [← hb0, b.repr_apply_apply]
    have hz1 : inner ℂ e1 z = b.repr z i1 := by rw [← hb1, b.repr_apply_apply]
    have hv_eq : v = w • u + (σ : ℂ) • e1 := by
      simp only [e1, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ_pos.ne',
        Complex.ofReal_one, one_smul, r]
      abel
    refine ⟨hz0, ?_⟩
    rw [hv_eq, inner_add_left, inner_smul_left, inner_smul_left, hz0, hz1]
    simp [Complex.conj_ofReal, i0, i1]

theorem integral_cplxGaussPi_unit_pair {d : ℕ} (hd : 2 ≤ d)
    (u v : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (F : ℂ → ℂ → ℂ) (hF_meas : Measurable (Function.uncurry F))
    (hF_int : Integrable (fun p : ℂ × ℂ =>
      F p.1 (star (inner ℂ u v) * p.1 + (Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) : ℂ) * p.2))
      (cplxGauss.prod cplxGauss)) :
    ∫ z : EuclideanSpace ℂ (Fin d), F (inner ℂ u z) (inner ℂ v z) ∂cplxGaussPi d =
      ∫ z₁ : ℂ, ∫ z₂ : ℂ,
        F z₁ (star (inner ℂ u v) * z₁ + (Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) : ℂ) * z₂)
        ∂cplxGauss ∂cplxGauss := by
  let w : ℂ := inner ℂ u v
  let σ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  obtain ⟨U, hU⟩ := exists_unitary_two_vectors hd u v hu hv
  let G : ℂ × ℂ → ℂ := fun p => F p.1 (star w * p.1 + (σ : ℂ) * p.2)
  have hG_meas : Measurable G :=
    hF_meas.comp (measurable_fst.prodMk
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  let π₂ : EuclideanSpace ℂ (Fin d) → ℂ × ℂ := fun z => (z ⟨0, by omega⟩, z ⟨1, by omega⟩)
  have hπ₂_meas : Measurable π₂ :=
    ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.measurable).prodMk
      ((EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).continuous.measurable)
  have heq : (fun z : EuclideanSpace ℂ (Fin d) => F (inner ℂ u z) (inner ℂ v z)) =
      fun z => G (π₂ (U z)) := by
    ext z; simp only [G, π₂, (hU z).1, (hU z).2]; rfl
  have hU_eq : ∫ z : EuclideanSpace ℂ (Fin d), G (π₂ (U z)) ∂cplxGaussPi d =
      ∫ z : EuclideanSpace ℂ (Fin d), G (π₂ z) ∂cplxGaussPi d := by
    have hcomp_mp := (measurePreserving_unitary U).integral_comp
      U.toHomeomorph.measurableEmbedding (fun z => G (π₂ z))
    exact hcomp_mp
  rw [heq, hU_eq]
  have hmap := map_first_two_cplxGaussPi hd
  have h1 : ∫ z : EuclideanSpace ℂ (Fin d), G (π₂ z) ∂cplxGaussPi d =
      ∫ p : ℂ × ℂ, G p ∂(cplxGauss.prod cplxGauss) := by
    rw [← hmap, integral_map hπ₂_meas.aemeasurable hG_meas.aestronglyMeasurable]
  rw [h1, integral_prod G hF_int]

theorem bilinear_expect_norm_le_M {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : BilinearBound m n A M)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (Φ Ψ : ℂ → ℂ) (hΦ_meas : Measurable Φ) (hΨ_meas : Measurable Ψ)
    (hΦ : ∀ z, ‖Φ z‖ ≤ 1) (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) :
    ‖∑ i : Fin m, ∑ j : Fin n,
      A i j * ∫ z : EuclideanSpace ℂ (Fin d),
        Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)) ∂cplxGaussPi d‖ ≤ M := by
  have hterm_int : ∀ i j, Integrable (fun z : EuclideanSpace ℂ (Fin d) =>
      A i j * (Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)))) (cplxGaussPi d) := by
    intro i j
    have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℂ (Fin d) =>
        A i j * (Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)))) (cplxGaussPi d) := by
      have hc1 : Measurable (fun z : EuclideanSpace ℂ (Fin d) => inner ℂ (u i) z) :=
        (continuous_const.inner continuous_id).measurable
      have hc2 : Measurable (fun z : EuclideanSpace ℂ (Fin d) => inner ℂ (v j) z) :=
        (continuous_const.inner continuous_id).measurable
      exact (measurable_const.mul ((hΦ_meas.comp hc1).mul
        (Complex.continuous_conj.measurable.comp (hΨ_meas.comp hc2)))).aestronglyMeasurable
    refine Integrable.of_bound hm ‖A i j‖ (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, norm_star]
    have h1 : ‖Φ (inner ℂ (u i) z)‖ * ‖Ψ (inner ℂ (v j) z)‖ ≤ 1 := by
      nlinarith [hΦ (inner ℂ (u i) z), hΨ (inner ℂ (v j) z), norm_nonneg (Φ (inner ℂ (u i) z)),
        norm_nonneg (Ψ (inner ℂ (v j) z))]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → EuclideanSpace ℂ (Fin d) → ℂ),
      (∀ a ∈ s, Integrable (f a) (cplxGaussPi d)) →
      Integrable (fun z => ∑ a ∈ s, f a z) (cplxGaussPi d) ∧
      ∫ z, (∑ a ∈ s, f a z) ∂cplxGaussPi d = ∑ a ∈ s, ∫ z, f a z ∂cplxGaussPi d := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have ⟨hfs_int, hfs_eq⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hfun : (fun z => ∑ b ∈ insert a s, f b z) = fun z => f a z + ∑ b ∈ s, f b z := by
        ext z; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨hfa.add hfs_int, (integral_add hfa hfs_int).trans (by rw [hfs_eq])⟩
  have hpull2 : ∑ i : Fin m, ∑ j : Fin n,
        A i j * ∫ z : EuclideanSpace ℂ (Fin d),
          Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)) ∂cplxGaussPi d =
      ∫ z : EuclideanSpace ℂ (Fin d),
        ∑ i : Fin m, ∑ j : Fin n,
          A i j * Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)) ∂cplxGaussPi d := by
    have hinner : ∀ i : Fin m,
        Integrable (fun z => ∑ j : Fin n, A i j * (Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z))))
          (cplxGaussPi d) ∧
        ∑ j : Fin n, A i j * ∫ z : EuclideanSpace ℂ (Fin d),
            Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)) ∂cplxGaussPi d =
          ∫ z : EuclideanSpace ℂ (Fin d),
            ∑ j : Fin n, A i j * (Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z))) ∂cplxGaussPi d := by
      intro i
      have h := hint_sum (Finset.univ : Finset (Fin n))
        (fun j z => A i j * (Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z))))
        (fun j _ => hterm_int i j)
      refine ⟨h.1, ?_⟩
      simp_rw [← integral_const_mul]
      exact h.2.symm
    have houter := hint_sum (Finset.univ : Finset (Fin m))
      (fun i z => ∑ j : Fin n, A i j * (Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z))))
      (fun i _ => (hinner i).1)
    simp_rw [fun i => (hinner i).2]
    rw [← houter.2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hpull2]
  have hsum_int : Integrable (fun z : EuclideanSpace ℂ (Fin d) =>
      ∑ i : Fin m, ∑ j : Fin n,
        A i j * Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z))) (cplxGaussPi d) := by
    refine (hint_sum (Finset.univ : Finset (Fin m))
      (fun i z => ∑ j : Fin n, A i j * Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)))
      fun i _ => ?_).1
    exact (hint_sum (Finset.univ : Finset (Fin n))
      (fun j z => A i j * Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)))
      fun j _ => (hterm_int i j).congr (Filter.Eventually.of_forall fun z => by ring)).1
  calc ‖∫ z : EuclideanSpace ℂ (Fin d),
        ∑ i : Fin m, ∑ j : Fin n,
          A i j * Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z)) ∂cplxGaussPi d‖
      ≤ ∫ z : EuclideanSpace ℂ (Fin d),
        ‖∑ i : Fin m, ∑ j : Fin n,
          A i j * Φ (inner ℂ (u i) z) * star (Ψ (inner ℂ (v j) z))‖ ∂cplxGaussPi d :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℂ (Fin d), M ∂cplxGaussPi d := by
        refine integral_mono hsum_int.norm (integrable_const M) fun z => ?_
        exact hA (fun i => Φ (inner ℂ (u i) z)) (fun j => star (Ψ (inner ℂ (v j) z)))
          (fun i => hΦ _) (fun j => by rw [norm_star]; exact hΨ _)
    _ = M := by simp

end ComplexGrothendieckUB
