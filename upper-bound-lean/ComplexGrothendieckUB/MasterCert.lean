module

public import ComplexGrothendieckUB.MasterMix
public import ComplexGrothendieckUB.MasterCertCheck

@[expose] public section

namespace ComplexGrothendieckUB

private lemma realRhoBranch_from_parts (Pq : List (ℕ × ℚ)) (K : ℕ) (R B MP tail : ℚ)
    (cover : List (ℚ × ℚ × List ℤ)) (tbl : List (ℤ × ℤ))
    (hpar : (1 : ℚ) < R ∧ 0 ≤ B ∧ B < 1 ∧ 0 ≤ MP ∧
      (Pq.map fun t => |t.2|).sum ≤ 1 ∧
      (Pq.map fun t => |t.2| * R ^ t.1).sum ≤ MP ∧
      ((piHiQ / 4) * MP) ^ 2 ≤ (1 - B) * (tail * R ^ K * (R - 1)) ^ 2 ∧
      0 ≤ tail)
    (hcov : checkDyCosCover ((mergeCosTerms (cosTermsRaw Pq R)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat B).1 0 piHiQ cover = true)
    (htbl : (dyRealRhoCoeffs K Pq).map (dyMul dyPi) = tbl)
    (hlt : K < tbl.length) :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ K, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (tbl.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (K + 1 + r)‖) ≤ (tail : ℝ) := by
  obtain ⟨hR, hB0, hB1, hMP, hL1, hMP_ok, htail_ok, htail_nn⟩ := hpar
  have hsph := checkDyRealRhoSphere_sound Pq R B cover (by linarith) hcov
  obtain ⟨q, hker, hhead, hsum, htail⟩ :=
    realRho_certified_branch Pq K R B MP tail hR hB0 hB1 hMP hL1 hMP_ok hsph htail_ok htail_nn
  refine ⟨q, hker, fun r hr => ?_, hsum, htail⟩
  obtain ⟨xr, hxeq, hxdy⟩ := hhead r hr
  refine ⟨xr, hxeq, ?_⟩
  rw [← htbl]
  have hlen : r < (dyRealRhoCoeffs K Pq).length := by
    have hEq := congrArg List.length htbl
    rw [List.length_map] at hEq
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some]
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hxdy

private theorem realRhoParams0_ok :
    (1 : ℚ) < realRhoR0 ∧ 0 ≤ realRhoB0 ∧ realRhoB0 < 1 ∧ 0 ≤ realRhoMP0 ∧
    (realRhoPq0.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq0.map fun t => |t.2| * realRhoR0 ^ t.1).sum ≤ realRhoMP0 ∧
    ((piHiQ / 4) * realRhoMP0) ^ 2 ≤ (1 - realRhoB0) * (realRhoTail0 * realRhoR0 ^ realRhoK0 * (realRhoR0 - 1)) ^ 2 ∧
    0 ≤ realRhoTail0 := by
  decide +kernel

theorem realRhoBranch0_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK0, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable0.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK0 + 1 + r)‖) ≤ (realRhoTail0 : ℝ) :=
  realRhoBranch_from_parts realRhoPq0 realRhoK0 realRhoR0 realRhoB0 realRhoMP0 realRhoTail0
    realRhoCover0 realRhoTable0 realRhoParams0_ok realRhoCover0_ok realRhoTable0_ok realRhoTable0_len

private theorem realRhoParams1_ok :
    (1 : ℚ) < realRhoR1 ∧ 0 ≤ realRhoB1 ∧ realRhoB1 < 1 ∧ 0 ≤ realRhoMP1 ∧
    (realRhoPq1.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq1.map fun t => |t.2| * realRhoR1 ^ t.1).sum ≤ realRhoMP1 ∧
    ((piHiQ / 4) * realRhoMP1) ^ 2 ≤ (1 - realRhoB1) * (realRhoTail1 * realRhoR1 ^ realRhoK1 * (realRhoR1 - 1)) ^ 2 ∧
    0 ≤ realRhoTail1 := by
  decide +kernel

theorem realRhoBranch1_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK1, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable1.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK1 + 1 + r)‖) ≤ (realRhoTail1 : ℝ) :=
  realRhoBranch_from_parts realRhoPq1 realRhoK1 realRhoR1 realRhoB1 realRhoMP1 realRhoTail1
    realRhoCover1 realRhoTable1 realRhoParams1_ok realRhoCover1_ok realRhoTable1_ok realRhoTable1_len

private theorem realRhoParams2_ok :
    (1 : ℚ) < realRhoR2 ∧ 0 ≤ realRhoB2 ∧ realRhoB2 < 1 ∧ 0 ≤ realRhoMP2 ∧
    (realRhoPq2.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq2.map fun t => |t.2| * realRhoR2 ^ t.1).sum ≤ realRhoMP2 ∧
    ((piHiQ / 4) * realRhoMP2) ^ 2 ≤ (1 - realRhoB2) * (realRhoTail2 * realRhoR2 ^ realRhoK2 * (realRhoR2 - 1)) ^ 2 ∧
    0 ≤ realRhoTail2 := by
  decide +kernel

theorem realRhoBranch2_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK2, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable2.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK2 + 1 + r)‖) ≤ (realRhoTail2 : ℝ) :=
  realRhoBranch_from_parts realRhoPq2 realRhoK2 realRhoR2 realRhoB2 realRhoMP2 realRhoTail2
    realRhoCover2 realRhoTable2 realRhoParams2_ok realRhoCover2_ok realRhoTable2_ok realRhoTable2_len

private theorem realRhoParams3_ok :
    (1 : ℚ) < realRhoR3 ∧ 0 ≤ realRhoB3 ∧ realRhoB3 < 1 ∧ 0 ≤ realRhoMP3 ∧
    (realRhoPq3.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq3.map fun t => |t.2| * realRhoR3 ^ t.1).sum ≤ realRhoMP3 ∧
    ((piHiQ / 4) * realRhoMP3) ^ 2 ≤ (1 - realRhoB3) * (realRhoTail3 * realRhoR3 ^ realRhoK3 * (realRhoR3 - 1)) ^ 2 ∧
    0 ≤ realRhoTail3 := by
  decide +kernel

theorem realRhoBranch3_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK3, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable3.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK3 + 1 + r)‖) ≤ (realRhoTail3 : ℝ) :=
  realRhoBranch_from_parts realRhoPq3 realRhoK3 realRhoR3 realRhoB3 realRhoMP3 realRhoTail3
    realRhoCover3 realRhoTable3 realRhoParams3_ok realRhoCover3_ok realRhoTable3_ok realRhoTable3_len

private theorem realRhoParams4_ok :
    (1 : ℚ) < realRhoR4 ∧ 0 ≤ realRhoB4 ∧ realRhoB4 < 1 ∧ 0 ≤ realRhoMP4 ∧
    (realRhoPq4.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq4.map fun t => |t.2| * realRhoR4 ^ t.1).sum ≤ realRhoMP4 ∧
    ((piHiQ / 4) * realRhoMP4) ^ 2 ≤ (1 - realRhoB4) * (realRhoTail4 * realRhoR4 ^ realRhoK4 * (realRhoR4 - 1)) ^ 2 ∧
    0 ≤ realRhoTail4 := by
  decide +kernel

theorem realRhoBranch4_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK4, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable4.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK4 + 1 + r)‖) ≤ (realRhoTail4 : ℝ) :=
  realRhoBranch_from_parts realRhoPq4 realRhoK4 realRhoR4 realRhoB4 realRhoMP4 realRhoTail4
    realRhoCover4 realRhoTable4 realRhoParams4_ok realRhoCover4_ok realRhoTable4_ok realRhoTable4_len

private theorem realRhoParams5_ok :
    (1 : ℚ) < realRhoR5 ∧ 0 ≤ realRhoB5 ∧ realRhoB5 < 1 ∧ 0 ≤ realRhoMP5 ∧
    (realRhoPq5.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq5.map fun t => |t.2| * realRhoR5 ^ t.1).sum ≤ realRhoMP5 ∧
    ((piHiQ / 4) * realRhoMP5) ^ 2 ≤ (1 - realRhoB5) * (realRhoTail5 * realRhoR5 ^ realRhoK5 * (realRhoR5 - 1)) ^ 2 ∧
    0 ≤ realRhoTail5 := by
  decide +kernel

theorem realRhoBranch5_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK5, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable5.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK5 + 1 + r)‖) ≤ (realRhoTail5 : ℝ) :=
  realRhoBranch_from_parts realRhoPq5 realRhoK5 realRhoR5 realRhoB5 realRhoMP5 realRhoTail5
    realRhoCover5 realRhoTable5 realRhoParams5_ok realRhoCover5_ok realRhoTable5_ok realRhoTable5_len

private theorem realRhoParams6_ok :
    (1 : ℚ) < realRhoR6 ∧ 0 ≤ realRhoB6 ∧ realRhoB6 < 1 ∧ 0 ≤ realRhoMP6 ∧
    (realRhoPq6.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq6.map fun t => |t.2| * realRhoR6 ^ t.1).sum ≤ realRhoMP6 ∧
    ((piHiQ / 4) * realRhoMP6) ^ 2 ≤ (1 - realRhoB6) * (realRhoTail6 * realRhoR6 ^ realRhoK6 * (realRhoR6 - 1)) ^ 2 ∧
    0 ≤ realRhoTail6 := by
  decide +kernel

theorem realRhoBranch6_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK6, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable6.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK6 + 1 + r)‖) ≤ (realRhoTail6 : ℝ) :=
  realRhoBranch_from_parts realRhoPq6 realRhoK6 realRhoR6 realRhoB6 realRhoMP6 realRhoTail6
    realRhoCover6 realRhoTable6 realRhoParams6_ok realRhoCover6_ok realRhoTable6_ok realRhoTable6_len

theorem zqBranch0_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ 360, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (zqTable0.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (360 + 1 + r)‖) ≤ (zqTail0 : ℝ) := by
  have hgF1 : checkDyZqChordGridRange zqCfReDy0 zqCfImDy0 0 zqSplitF0 (zqGrid512_F1_0.map fun k => mkRat k 512) = true := by
    have h0 : (0 : ℚ) = mkRat 0 512 := rfl
    have hs : zqSplitF0 = mkRat zqSplitF512_0 512 := by decide +kernel
    rw [h0, hs, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_F1_0_ok
  have hgF2 : checkDyZqChordGridRange zqCfReDy0 zqCfImDy0 zqSplitF0 24 (zqGrid512_F2_0.map fun k => mkRat k 512) = true := by
    have hs : zqSplitF0 = mkRat zqSplitF512_0 512 := by decide +kernel
    have h24 : (24 : ℚ) = mkRat 12288 512 := by decide +kernel
    rw [hs, h24, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_F2_0_ok
  have hgG1 : checkDyZqChordGridRange zqCgReDy0 zqCgImDy0 0 zqSplitG0 (zqGrid512_G1_0.map fun k => mkRat k 512) = true := by
    have h0 : (0 : ℚ) = mkRat 0 512 := rfl
    have hs : zqSplitG0 = mkRat zqSplitG512_0 512 := by decide +kernel
    rw [h0, hs, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_G1_0_ok
  have hgG2 : checkDyZqChordGridRange zqCgReDy0 zqCgImDy0 zqSplitG0 24 (zqGrid512_G2_0.map fun k => mkRat k 512) = true := by
    have hs : zqSplitG0 = mkRat zqSplitG512_0 512 := by decide +kernel
    have h24 : (24 : ℚ) = mkRat 12288 512 := by decide +kernel
    rw [hs, h24, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_G2_0_ok
  obtain ⟨hker, hhead, hsum, htail⟩ :=
    zeroQuad_certified_branch zqCfRe0 zqCfIm0 zqCgRe0 zqCgIm0 zqCfN0 zqCgN0
      zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0
      zqCfReDy0_eq zqCfImDy0_eq zqCgReDy0_eq zqCgImDy0_eq
      zqSplitF0 zqSplitG0 (by decide +kernel) (by decide +kernel)
      (zqGrid512_F1_0.map fun k => mkRat k 512) (zqGrid512_F2_0.map fun k => mkRat k 512)
      (zqGrid512_G1_0.map fun k => mkRat k 512) (zqGrid512_G2_0.map fun k => mkRat k 512)
      hgF1 hgF2 zqTail24F0_ok hgG1 hgG2 zqTail24G0_ok zqOrth0_ok
  refine ⟨fun r => (zqSeriesCoeff (mkZqC zqCfRe0 zqCfIm0) (mkZqC zqCgRe0 zqCgIm0) r : ℂ),
    hker, fun r hr => ?_, hsum, ?_⟩
  · rw [← zqTable0_eq]; exact hhead r hr
  · rw [← zqTail0_eq]; exact htail

theorem zqBranch1_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ 360, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (zqTable1.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (360 + 1 + r)‖) ≤ (zqTail1 : ℝ) := by
  have hgF1 : checkDyZqChordGridRange zqCfReDy1 zqCfImDy1 0 zqSplitF1 (zqGrid512_F1_1.map fun k => mkRat k 512) = true := by
    have h0 : (0 : ℚ) = mkRat 0 512 := rfl
    have hs : zqSplitF1 = mkRat zqSplitF512_1 512 := by decide +kernel
    rw [h0, hs, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_F1_1_ok
  have hgF2 : checkDyZqChordGridRange zqCfReDy1 zqCfImDy1 zqSplitF1 24 (zqGrid512_F2_1.map fun k => mkRat k 512) = true := by
    have hs : zqSplitF1 = mkRat zqSplitF512_1 512 := by decide +kernel
    have h24 : (24 : ℚ) = mkRat 12288 512 := by decide +kernel
    rw [hs, h24, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_F2_1_ok
  have hgG1 : checkDyZqChordGridRange zqCgReDy1 zqCgImDy1 0 zqSplitG1 (zqGrid512_G1_1.map fun k => mkRat k 512) = true := by
    have h0 : (0 : ℚ) = mkRat 0 512 := rfl
    have hs : zqSplitG1 = mkRat zqSplitG512_1 512 := by decide +kernel
    rw [h0, hs, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_G1_1_ok
  have hgG2 : checkDyZqChordGridRange zqCgReDy1 zqCgImDy1 zqSplitG1 24 (zqGrid512_G2_1.map fun k => mkRat k 512) = true := by
    have hs : zqSplitG1 = mkRat zqSplitG512_1 512 := by decide +kernel
    have h24 : (24 : ℚ) = mkRat 12288 512 := by decide +kernel
    rw [hs, h24, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_G2_1_ok
  obtain ⟨hker, hhead, hsum, htail⟩ :=
    zeroQuad_certified_branch zqCfRe1 zqCfIm1 zqCgRe1 zqCgIm1 zqCfN1 zqCgN1
      zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1
      zqCfReDy1_eq zqCfImDy1_eq zqCgReDy1_eq zqCgImDy1_eq
      zqSplitF1 zqSplitG1 (by decide +kernel) (by decide +kernel)
      (zqGrid512_F1_1.map fun k => mkRat k 512) (zqGrid512_F2_1.map fun k => mkRat k 512)
      (zqGrid512_G1_1.map fun k => mkRat k 512) (zqGrid512_G2_1.map fun k => mkRat k 512)
      hgF1 hgF2 zqTail24F1_ok hgG1 hgG2 zqTail24G1_ok zqOrth1_ok
  refine ⟨fun r => (zqSeriesCoeff (mkZqC zqCfRe1 zqCfIm1) (mkZqC zqCgRe1 zqCgIm1) r : ℂ),
    hker, fun r hr => ?_, hsum, ?_⟩
  · rw [← zqTable1_eq]; exact hhead r hr
  · rw [← zqTail1_eq]; exact htail

theorem zqBranch2_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ 360, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (zqTable2.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (360 + 1 + r)‖) ≤ (zqTail2 : ℝ) := by
  have hgF1 : checkDyZqChordGridRange zqCfReDy2 zqCfImDy2 0 zqSplitF2 (zqGrid512_F1_2.map fun k => mkRat k 512) = true := by
    have h0 : (0 : ℚ) = mkRat 0 512 := rfl
    have hs : zqSplitF2 = mkRat zqSplitF512_2 512 := by decide +kernel
    rw [h0, hs, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_F1_2_ok
  have hgF2 : checkDyZqChordGridRange zqCfReDy2 zqCfImDy2 zqSplitF2 24 (zqGrid512_F2_2.map fun k => mkRat k 512) = true := by
    have hs : zqSplitF2 = mkRat zqSplitF512_2 512 := by decide +kernel
    have h24 : (24 : ℚ) = mkRat 12288 512 := by decide +kernel
    rw [hs, h24, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_F2_2_ok
  have hgG1 : checkDyZqChordGridRange zqCgReDy2 zqCgImDy2 0 zqSplitG2 (zqGrid512_G1_2.map fun k => mkRat k 512) = true := by
    have h0 : (0 : ℚ) = mkRat 0 512 := rfl
    have hs : zqSplitG2 = mkRat zqSplitG512_2 512 := by decide +kernel
    rw [h0, hs, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_G1_2_ok
  have hgG2 : checkDyZqChordGridRange zqCgReDy2 zqCgImDy2 zqSplitG2 24 (zqGrid512_G2_2.map fun k => mkRat k 512) = true := by
    have hs : zqSplitG2 = mkRat zqSplitG512_2 512 := by decide +kernel
    have h24 : (24 : ℚ) = mkRat 12288 512 := by decide +kernel
    rw [hs, h24, ← checkDyZqChordGridIntRange_eq_rat]; exact zqGrid512_G2_2_ok
  obtain ⟨hker, hhead, hsum, htail⟩ :=
    zeroQuad_certified_branch zqCfRe2 zqCfIm2 zqCgRe2 zqCgIm2 zqCfN2 zqCgN2
      zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2
      zqCfReDy2_eq zqCfImDy2_eq zqCgReDy2_eq zqCgImDy2_eq
      zqSplitF2 zqSplitG2 (by decide +kernel) (by decide +kernel)
      (zqGrid512_F1_2.map fun k => mkRat k 512) (zqGrid512_F2_2.map fun k => mkRat k 512)
      (zqGrid512_G1_2.map fun k => mkRat k 512) (zqGrid512_G2_2.map fun k => mkRat k 512)
      hgF1 hgF2 zqTail24F2_ok hgG1 hgG2 zqTail24G2_ok zqOrth2_ok
  refine ⟨fun r => (zqSeriesCoeff (mkZqC zqCfRe2 zqCfIm2) (mkZqC zqCgRe2 zqCgIm2) r : ℂ),
    hker, fun r hr => ?_, hsum, ?_⟩
  · rw [← zqTable2_eq]; exact hhead r hr
  · rw [← zqTail2_eq]; exact htail

private theorem mixW_sum_le_one : (∑ b : Fin 10, mixW b) ≤ 1 := by decide +kernel

private lemma list_foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (l : List α) (init : α) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih => simp [List.foldl_cons, List.sum_cons, ih, add_assoc]

private lemma mixQMixIvl_eq (r : ℕ) :
    (∑ b : Fin 10, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)) =
    mixQMixIvlList r := by
  have hfold : ∀ (l : List (Fin 10)) (acc : ℤ × ℤ),
      l.foldl (fun a b => if r ≤ mixK b then dyAdd a (dyMul (mixWDy b) ((mixTbl b).getD r (0, 0))) else a) acc =
      acc + (l.map fun b => if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, mixWDy_eq b]
      split_ifs with h
      · rw [ih]; change (acc.1 + _, acc.2 + _) + _ = _; ext <;> simp [add_assoc]
      · rw [ih]; ext <;> simp
  rw [Fin.sum_univ_def, mixQMixIvlList, hfold]
  ext <;> simp

private lemma sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range n, f k) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private lemma mixMaster_ok :
    let qMixIvl : ℕ → ℤ × ℤ := fun r =>
      ∑ b : Fin 10, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)
    let headAbsHi : ℤ := ∑ r ∈ Finset.Icc 1 360, dyAbsHi (qMixIvl r)
    let tailHi : ℤ := ∑ b : Fin 10, (dyOfRat (mixW b * mixTail b)).2
    let denomLo : ℤ := (qMixIvl 0).1 - headAbsHi - tailHi
    (0 : ℤ) < denomLo ∧ (500000 : ℚ) * (dyScale : ℚ) ≤ (702449 : ℚ) * (denomLo : ℚ) := by
  dsimp only
  have hq : ∀ r, (∑ b : Fin 10, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)) = mixQMixIvlList r := mixQMixIvl_eq
  have hhead : (∑ r ∈ Finset.Icc 1 360, dyAbsHi (∑ b : Fin 10, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0))) = mixHeadAbsHiList := by
    simp_rw [hq]
    rw [mixHeadAbsHiList, list_foldl_add_eq_sum, zero_add]
    have hIcc : Finset.Icc 1 360 = (Finset.range 360).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega), sum_range_eq_list_sum]
  have htail : (∑ b : Fin 10, (dyOfRat (mixW b * mixTail b)).2) = mixTailHiList := by
    rw [mixTailHiList, list_foldl_add_eq_sum, zero_add, Fin.sum_univ_def]
  rw [hq 0, hhead, htail]
  exact mixMasterList_ok

theorem complex_grothendieck_hilbertSup_bound {m n : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : BilinearBound m n A M) :
    hilbertSup m n A ≤ ((702449 : ℝ) / 500000) * M := by
  obtain ⟨q0, hk0, hh0, hs0, ht0⟩ := realRhoBranch0_cert
  obtain ⟨q1, hk1, hh1, hs1, ht1⟩ := realRhoBranch1_cert
  obtain ⟨q2, hk2, hh2, hs2, ht2⟩ := realRhoBranch2_cert
  obtain ⟨q3, hk3, hh3, hs3, ht3⟩ := realRhoBranch3_cert
  obtain ⟨q4, hk4, hh4, hs4, ht4⟩ := realRhoBranch4_cert
  obtain ⟨q5, hk5, hh5, hs5, ht5⟩ := realRhoBranch5_cert
  obtain ⟨q6, hk6, hh6, hs6, ht6⟩ := realRhoBranch6_cert
  obtain ⟨q7, hk7, hh7, hs7, ht7⟩ := zqBranch0_cert
  obtain ⟨q8, hk8, hh8, hs8, ht8⟩ := zqBranch1_cert
  obtain ⟨q9, hk9, hh9, hs9, ht9⟩ := zqBranch2_cert
  let q : Fin 10 → ℕ → ℂ := fun b =>
    match b.val with
    | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | 4 => q4
    | 5 => q5 | 6 => q6 | 7 => q7 | 8 => q8 | _ => q9
  have hhead : ∀ b r, r ≤ mixK b → ∃ xr : ℝ, q b r = (xr : ℂ) ∧ dyContains ((mixTbl b).getD r (0, 0)) xr := by
    intro b; fin_cases b
    · exact hh0
    · exact hh1
    · exact hh2
    · exact hh3
    · exact hh4
    · exact hh5
    · exact hh6
    · exact hh7
    · exact hh8
    · exact hh9
  have hsum : ∀ b, Summable (fun r : ℕ => ‖q b r‖) := by
    intro b; fin_cases b
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs3
    · exact hs4
    · exact hs5
    · exact hs6
    · exact hs7
    · exact hs8
    · exact hs9
  have htail : ∀ b, (∑' r : ℕ, ‖q b (mixK b + 1 + r)‖) ≤ (mixTail b : ℝ) := by
    intro b; fin_cases b
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
    · exact ht6
    · exact ht7
    · exact ht8
    · exact ht9
  have hker : ∀ b {m' n' d : ℕ} (A' : Fin m' → Fin n' → ℂ) (M' : ℝ), BilinearBound m' n' A' M' →
      ∀ (u : Fin m' → EuclideanSpace ℂ (Fin d)) (v : Fin n' → EuclideanSpace ℂ (Fin d)),
        (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
        ‖∑ i : Fin m', ∑ j : Fin n',
          A' i j * (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M' := by
    intro b; fin_cases b
    · exact hk0
    · exact hk1
    · exact hk2
    · exact hk3
    · exact hk4
    · exact hk5
    · exact hk6
    · exact hk7
    · exact hk8
    · exact hk9
  have hres := master_mixture_bound 360 mixW mixW_nonneg mixW_sum_le_one mixK mixK_le_360 q mixTbl mixTail
    mixTail_nonneg hhead hsum htail hker 702449 500000 (by norm_num) (by norm_num) mixMaster_ok A M hA
  simpa using hres

end ComplexGrothendieckUB
