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

private theorem realRhoParams7_ok :
    (1 : ℚ) < realRhoR7 ∧ 0 ≤ realRhoB7 ∧ realRhoB7 < 1 ∧ 0 ≤ realRhoMP7 ∧
    (realRhoPq7.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq7.map fun t => |t.2| * realRhoR7 ^ t.1).sum ≤ realRhoMP7 ∧
    ((piHiQ / 4) * realRhoMP7) ^ 2 ≤ (1 - realRhoB7) * (realRhoTail7 * realRhoR7 ^ realRhoK7 * (realRhoR7 - 1)) ^ 2 ∧
    0 ≤ realRhoTail7 := by
  decide +kernel

theorem realRhoBranch7_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK7, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable7.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK7 + 1 + r)‖) ≤ (realRhoTail7 : ℝ) :=
  realRhoBranch_from_parts realRhoPq7 realRhoK7 realRhoR7 realRhoB7 realRhoMP7 realRhoTail7
    realRhoCover7 realRhoTable7 realRhoParams7_ok realRhoCover7_ok realRhoTable7_ok realRhoTable7_len

private theorem realRhoParams8_ok :
    (1 : ℚ) < realRhoR8 ∧ 0 ≤ realRhoB8 ∧ realRhoB8 < 1 ∧ 0 ≤ realRhoMP8 ∧
    (realRhoPq8.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq8.map fun t => |t.2| * realRhoR8 ^ t.1).sum ≤ realRhoMP8 ∧
    ((piHiQ / 4) * realRhoMP8) ^ 2 ≤ (1 - realRhoB8) * (realRhoTail8 * realRhoR8 ^ realRhoK8 * (realRhoR8 - 1)) ^ 2 ∧
    0 ≤ realRhoTail8 := by
  decide +kernel

theorem realRhoBranch8_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK8, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable8.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK8 + 1 + r)‖) ≤ (realRhoTail8 : ℝ) :=
  realRhoBranch_from_parts realRhoPq8 realRhoK8 realRhoR8 realRhoB8 realRhoMP8 realRhoTail8
    realRhoCover8 realRhoTable8 realRhoParams8_ok realRhoCover8_ok realRhoTable8_ok realRhoTable8_len

private theorem realRhoParams9_ok :
    (1 : ℚ) < realRhoR9 ∧ 0 ≤ realRhoB9 ∧ realRhoB9 < 1 ∧ 0 ≤ realRhoMP9 ∧
    (realRhoPq9.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq9.map fun t => |t.2| * realRhoR9 ^ t.1).sum ≤ realRhoMP9 ∧
    ((piHiQ / 4) * realRhoMP9) ^ 2 ≤ (1 - realRhoB9) * (realRhoTail9 * realRhoR9 ^ realRhoK9 * (realRhoR9 - 1)) ^ 2 ∧
    0 ≤ realRhoTail9 := by
  decide +kernel

theorem realRhoBranch9_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK9, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable9.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK9 + 1 + r)‖) ≤ (realRhoTail9 : ℝ) :=
  realRhoBranch_from_parts realRhoPq9 realRhoK9 realRhoR9 realRhoB9 realRhoMP9 realRhoTail9
    realRhoCover9 realRhoTable9 realRhoParams9_ok realRhoCover9_ok realRhoTable9_ok realRhoTable9_len

private theorem realRhoParams10_ok :
    (1 : ℚ) < realRhoR10 ∧ 0 ≤ realRhoB10 ∧ realRhoB10 < 1 ∧ 0 ≤ realRhoMP10 ∧
    (realRhoPq10.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq10.map fun t => |t.2| * realRhoR10 ^ t.1).sum ≤ realRhoMP10 ∧
    ((piHiQ / 4) * realRhoMP10) ^ 2 ≤ (1 - realRhoB10) * (realRhoTail10 * realRhoR10 ^ realRhoK10 * (realRhoR10 - 1)) ^ 2 ∧
    0 ≤ realRhoTail10 := by
  decide +kernel

theorem realRhoBranch10_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK10, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable10.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK10 + 1 + r)‖) ≤ (realRhoTail10 : ℝ) :=
  realRhoBranch_from_parts realRhoPq10 realRhoK10 realRhoR10 realRhoB10 realRhoMP10 realRhoTail10
    realRhoCover10 realRhoTable10 realRhoParams10_ok realRhoCover10_ok realRhoTable10_ok realRhoTable10_len

private theorem realRhoParams11_ok :
    (1 : ℚ) < realRhoR11 ∧ 0 ≤ realRhoB11 ∧ realRhoB11 < 1 ∧ 0 ≤ realRhoMP11 ∧
    (realRhoPq11.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq11.map fun t => |t.2| * realRhoR11 ^ t.1).sum ≤ realRhoMP11 ∧
    ((piHiQ / 4) * realRhoMP11) ^ 2 ≤ (1 - realRhoB11) * (realRhoTail11 * realRhoR11 ^ realRhoK11 * (realRhoR11 - 1)) ^ 2 ∧
    0 ≤ realRhoTail11 := by
  decide +kernel

theorem realRhoBranch11_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK11, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable11.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK11 + 1 + r)‖) ≤ (realRhoTail11 : ℝ) :=
  realRhoBranch_from_parts realRhoPq11 realRhoK11 realRhoR11 realRhoB11 realRhoMP11 realRhoTail11
    realRhoCover11 realRhoTable11 realRhoParams11_ok realRhoCover11_ok realRhoTable11_ok realRhoTable11_len

private theorem realRhoParams12_ok :
    (1 : ℚ) < realRhoR12 ∧ 0 ≤ realRhoB12 ∧ realRhoB12 < 1 ∧ 0 ≤ realRhoMP12 ∧
    (realRhoPq12.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq12.map fun t => |t.2| * realRhoR12 ^ t.1).sum ≤ realRhoMP12 ∧
    ((piHiQ / 4) * realRhoMP12) ^ 2 ≤ (1 - realRhoB12) * (realRhoTail12 * realRhoR12 ^ realRhoK12 * (realRhoR12 - 1)) ^ 2 ∧
    0 ≤ realRhoTail12 := by
  decide +kernel

theorem realRhoBranch12_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK12, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable12.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK12 + 1 + r)‖) ≤ (realRhoTail12 : ℝ) :=
  realRhoBranch_from_parts realRhoPq12 realRhoK12 realRhoR12 realRhoB12 realRhoMP12 realRhoTail12
    realRhoCover12 realRhoTable12 realRhoParams12_ok realRhoCover12_ok realRhoTable12_ok realRhoTable12_len

private theorem realRhoParams13_ok :
    (1 : ℚ) < realRhoR13 ∧ 0 ≤ realRhoB13 ∧ realRhoB13 < 1 ∧ 0 ≤ realRhoMP13 ∧
    (realRhoPq13.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq13.map fun t => |t.2| * realRhoR13 ^ t.1).sum ≤ realRhoMP13 ∧
    ((piHiQ / 4) * realRhoMP13) ^ 2 ≤ (1 - realRhoB13) * (realRhoTail13 * realRhoR13 ^ realRhoK13 * (realRhoR13 - 1)) ^ 2 ∧
    0 ≤ realRhoTail13 := by
  decide +kernel

theorem realRhoBranch13_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK13, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable13.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK13 + 1 + r)‖) ≤ (realRhoTail13 : ℝ) :=
  realRhoBranch_from_parts realRhoPq13 realRhoK13 realRhoR13 realRhoB13 realRhoMP13 realRhoTail13
    realRhoCover13 realRhoTable13 realRhoParams13_ok realRhoCover13_ok realRhoTable13_ok realRhoTable13_len

private theorem realRhoParams14_ok :
    (1 : ℚ) < realRhoR14 ∧ 0 ≤ realRhoB14 ∧ realRhoB14 < 1 ∧ 0 ≤ realRhoMP14 ∧
    (realRhoPq14.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq14.map fun t => |t.2| * realRhoR14 ^ t.1).sum ≤ realRhoMP14 ∧
    ((piHiQ / 4) * realRhoMP14) ^ 2 ≤ (1 - realRhoB14) * (realRhoTail14 * realRhoR14 ^ realRhoK14 * (realRhoR14 - 1)) ^ 2 ∧
    0 ≤ realRhoTail14 := by
  decide +kernel

theorem realRhoBranch14_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK14, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable14.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK14 + 1 + r)‖) ≤ (realRhoTail14 : ℝ) :=
  realRhoBranch_from_parts realRhoPq14 realRhoK14 realRhoR14 realRhoB14 realRhoMP14 realRhoTail14
    realRhoCover14 realRhoTable14 realRhoParams14_ok realRhoCover14_ok realRhoTable14_ok realRhoTable14_len

private theorem realRhoParams15_ok :
    (1 : ℚ) < realRhoR15 ∧ 0 ≤ realRhoB15 ∧ realRhoB15 < 1 ∧ 0 ≤ realRhoMP15 ∧
    (realRhoPq15.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq15.map fun t => |t.2| * realRhoR15 ^ t.1).sum ≤ realRhoMP15 ∧
    ((piHiQ / 4) * realRhoMP15) ^ 2 ≤ (1 - realRhoB15) * (realRhoTail15 * realRhoR15 ^ realRhoK15 * (realRhoR15 - 1)) ^ 2 ∧
    0 ≤ realRhoTail15 := by
  decide +kernel

theorem realRhoBranch15_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK15, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable15.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK15 + 1 + r)‖) ≤ (realRhoTail15 : ℝ) :=
  realRhoBranch_from_parts realRhoPq15 realRhoK15 realRhoR15 realRhoB15 realRhoMP15 realRhoTail15
    realRhoCover15 realRhoTable15 realRhoParams15_ok realRhoCover15_ok realRhoTable15_ok realRhoTable15_len

private theorem realRhoParams16_ok :
    (1 : ℚ) < realRhoR16 ∧ 0 ≤ realRhoB16 ∧ realRhoB16 < 1 ∧ 0 ≤ realRhoMP16 ∧
    (realRhoPq16.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq16.map fun t => |t.2| * realRhoR16 ^ t.1).sum ≤ realRhoMP16 ∧
    ((piHiQ / 4) * realRhoMP16) ^ 2 ≤ (1 - realRhoB16) * (realRhoTail16 * realRhoR16 ^ realRhoK16 * (realRhoR16 - 1)) ^ 2 ∧
    0 ≤ realRhoTail16 := by
  decide +kernel

theorem realRhoBranch16_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK16, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable16.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK16 + 1 + r)‖) ≤ (realRhoTail16 : ℝ) :=
  realRhoBranch_from_parts realRhoPq16 realRhoK16 realRhoR16 realRhoB16 realRhoMP16 realRhoTail16
    realRhoCover16 realRhoTable16 realRhoParams16_ok realRhoCover16_ok realRhoTable16_ok realRhoTable16_len

private theorem realRhoParams17_ok :
    (1 : ℚ) < realRhoR17 ∧ 0 ≤ realRhoB17 ∧ realRhoB17 < 1 ∧ 0 ≤ realRhoMP17 ∧
    (realRhoPq17.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq17.map fun t => |t.2| * realRhoR17 ^ t.1).sum ≤ realRhoMP17 ∧
    ((piHiQ / 4) * realRhoMP17) ^ 2 ≤ (1 - realRhoB17) * (realRhoTail17 * realRhoR17 ^ realRhoK17 * (realRhoR17 - 1)) ^ 2 ∧
    0 ≤ realRhoTail17 := by
  decide +kernel

theorem realRhoBranch17_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK17, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable17.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK17 + 1 + r)‖) ≤ (realRhoTail17 : ℝ) :=
  realRhoBranch_from_parts realRhoPq17 realRhoK17 realRhoR17 realRhoB17 realRhoMP17 realRhoTail17
    realRhoCover17 realRhoTable17 realRhoParams17_ok realRhoCover17_ok realRhoTable17_ok realRhoTable17_len

private theorem realRhoParams18_ok :
    (1 : ℚ) < realRhoR18 ∧ 0 ≤ realRhoB18 ∧ realRhoB18 < 1 ∧ 0 ≤ realRhoMP18 ∧
    (realRhoPq18.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq18.map fun t => |t.2| * realRhoR18 ^ t.1).sum ≤ realRhoMP18 ∧
    ((piHiQ / 4) * realRhoMP18) ^ 2 ≤ (1 - realRhoB18) * (realRhoTail18 * realRhoR18 ^ realRhoK18 * (realRhoR18 - 1)) ^ 2 ∧
    0 ≤ realRhoTail18 := by
  decide +kernel

theorem realRhoBranch18_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK18, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable18.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK18 + 1 + r)‖) ≤ (realRhoTail18 : ℝ) :=
  realRhoBranch_from_parts realRhoPq18 realRhoK18 realRhoR18 realRhoB18 realRhoMP18 realRhoTail18
    realRhoCover18 realRhoTable18 realRhoParams18_ok realRhoCover18_ok realRhoTable18_ok realRhoTable18_len

private theorem realRhoParams19_ok :
    (1 : ℚ) < realRhoR19 ∧ 0 ≤ realRhoB19 ∧ realRhoB19 < 1 ∧ 0 ≤ realRhoMP19 ∧
    (realRhoPq19.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq19.map fun t => |t.2| * realRhoR19 ^ t.1).sum ≤ realRhoMP19 ∧
    ((piHiQ / 4) * realRhoMP19) ^ 2 ≤ (1 - realRhoB19) * (realRhoTail19 * realRhoR19 ^ realRhoK19 * (realRhoR19 - 1)) ^ 2 ∧
    0 ≤ realRhoTail19 := by
  decide +kernel

theorem realRhoBranch19_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK19, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable19.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK19 + 1 + r)‖) ≤ (realRhoTail19 : ℝ) :=
  realRhoBranch_from_parts realRhoPq19 realRhoK19 realRhoR19 realRhoB19 realRhoMP19 realRhoTail19
    realRhoCover19 realRhoTable19 realRhoParams19_ok realRhoCover19_ok realRhoTable19_ok realRhoTable19_len

private theorem realRhoParams20_ok :
    (1 : ℚ) < realRhoR20 ∧ 0 ≤ realRhoB20 ∧ realRhoB20 < 1 ∧ 0 ≤ realRhoMP20 ∧
    (realRhoPq20.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq20.map fun t => |t.2| * realRhoR20 ^ t.1).sum ≤ realRhoMP20 ∧
    ((piHiQ / 4) * realRhoMP20) ^ 2 ≤ (1 - realRhoB20) * (realRhoTail20 * realRhoR20 ^ realRhoK20 * (realRhoR20 - 1)) ^ 2 ∧
    0 ≤ realRhoTail20 := by
  decide +kernel

theorem realRhoBranch20_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK20, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable20.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK20 + 1 + r)‖) ≤ (realRhoTail20 : ℝ) :=
  realRhoBranch_from_parts realRhoPq20 realRhoK20 realRhoR20 realRhoB20 realRhoMP20 realRhoTail20
    realRhoCover20 realRhoTable20 realRhoParams20_ok realRhoCover20_ok realRhoTable20_ok realRhoTable20_len

private theorem realRhoParams21_ok :
    (1 : ℚ) < realRhoR21 ∧ 0 ≤ realRhoB21 ∧ realRhoB21 < 1 ∧ 0 ≤ realRhoMP21 ∧
    (realRhoPq21.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq21.map fun t => |t.2| * realRhoR21 ^ t.1).sum ≤ realRhoMP21 ∧
    ((piHiQ / 4) * realRhoMP21) ^ 2 ≤ (1 - realRhoB21) * (realRhoTail21 * realRhoR21 ^ realRhoK21 * (realRhoR21 - 1)) ^ 2 ∧
    0 ≤ realRhoTail21 := by
  decide +kernel

theorem realRhoBranch21_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK21, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable21.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK21 + 1 + r)‖) ≤ (realRhoTail21 : ℝ) :=
  realRhoBranch_from_parts realRhoPq21 realRhoK21 realRhoR21 realRhoB21 realRhoMP21 realRhoTail21
    realRhoCover21 realRhoTable21 realRhoParams21_ok realRhoCover21_ok realRhoTable21_ok realRhoTable21_len

private theorem realRhoParams22_ok :
    (1 : ℚ) < realRhoR22 ∧ 0 ≤ realRhoB22 ∧ realRhoB22 < 1 ∧ 0 ≤ realRhoMP22 ∧
    (realRhoPq22.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq22.map fun t => |t.2| * realRhoR22 ^ t.1).sum ≤ realRhoMP22 ∧
    ((piHiQ / 4) * realRhoMP22) ^ 2 ≤ (1 - realRhoB22) * (realRhoTail22 * realRhoR22 ^ realRhoK22 * (realRhoR22 - 1)) ^ 2 ∧
    0 ≤ realRhoTail22 := by
  decide +kernel

theorem realRhoBranch22_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK22, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable22.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK22 + 1 + r)‖) ≤ (realRhoTail22 : ℝ) :=
  realRhoBranch_from_parts realRhoPq22 realRhoK22 realRhoR22 realRhoB22 realRhoMP22 realRhoTail22
    realRhoCover22 realRhoTable22 realRhoParams22_ok realRhoCover22_ok realRhoTable22_ok realRhoTable22_len

private theorem realRhoParams23_ok :
    (1 : ℚ) < realRhoR23 ∧ 0 ≤ realRhoB23 ∧ realRhoB23 < 1 ∧ 0 ≤ realRhoMP23 ∧
    (realRhoPq23.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq23.map fun t => |t.2| * realRhoR23 ^ t.1).sum ≤ realRhoMP23 ∧
    ((piHiQ / 4) * realRhoMP23) ^ 2 ≤ (1 - realRhoB23) * (realRhoTail23 * realRhoR23 ^ realRhoK23 * (realRhoR23 - 1)) ^ 2 ∧
    0 ≤ realRhoTail23 := by
  decide +kernel

theorem realRhoBranch23_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK23, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable23.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK23 + 1 + r)‖) ≤ (realRhoTail23 : ℝ) :=
  realRhoBranch_from_parts realRhoPq23 realRhoK23 realRhoR23 realRhoB23 realRhoMP23 realRhoTail23
    realRhoCover23 realRhoTable23 realRhoParams23_ok realRhoCover23_ok realRhoTable23_ok realRhoTable23_len

private theorem realRhoParams24_ok :
    (1 : ℚ) < realRhoR24 ∧ 0 ≤ realRhoB24 ∧ realRhoB24 < 1 ∧ 0 ≤ realRhoMP24 ∧
    (realRhoPq24.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq24.map fun t => |t.2| * realRhoR24 ^ t.1).sum ≤ realRhoMP24 ∧
    ((piHiQ / 4) * realRhoMP24) ^ 2 ≤ (1 - realRhoB24) * (realRhoTail24 * realRhoR24 ^ realRhoK24 * (realRhoR24 - 1)) ^ 2 ∧
    0 ≤ realRhoTail24 := by
  decide +kernel

theorem realRhoBranch24_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK24, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable24.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK24 + 1 + r)‖) ≤ (realRhoTail24 : ℝ) :=
  realRhoBranch_from_parts realRhoPq24 realRhoK24 realRhoR24 realRhoB24 realRhoMP24 realRhoTail24
    realRhoCover24 realRhoTable24 realRhoParams24_ok realRhoCover24_ok realRhoTable24_ok realRhoTable24_len

private theorem realRhoParams25_ok :
    (1 : ℚ) < realRhoR25 ∧ 0 ≤ realRhoB25 ∧ realRhoB25 < 1 ∧ 0 ≤ realRhoMP25 ∧
    (realRhoPq25.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq25.map fun t => |t.2| * realRhoR25 ^ t.1).sum ≤ realRhoMP25 ∧
    ((piHiQ / 4) * realRhoMP25) ^ 2 ≤ (1 - realRhoB25) * (realRhoTail25 * realRhoR25 ^ realRhoK25 * (realRhoR25 - 1)) ^ 2 ∧
    0 ≤ realRhoTail25 := by
  decide +kernel

theorem realRhoBranch25_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK25, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable25.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK25 + 1 + r)‖) ≤ (realRhoTail25 : ℝ) :=
  realRhoBranch_from_parts realRhoPq25 realRhoK25 realRhoR25 realRhoB25 realRhoMP25 realRhoTail25
    realRhoCover25 realRhoTable25 realRhoParams25_ok realRhoCover25_ok realRhoTable25_ok realRhoTable25_len

private theorem realRhoParams26_ok :
    (1 : ℚ) < realRhoR26 ∧ 0 ≤ realRhoB26 ∧ realRhoB26 < 1 ∧ 0 ≤ realRhoMP26 ∧
    (realRhoPq26.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq26.map fun t => |t.2| * realRhoR26 ^ t.1).sum ≤ realRhoMP26 ∧
    ((piHiQ / 4) * realRhoMP26) ^ 2 ≤ (1 - realRhoB26) * (realRhoTail26 * realRhoR26 ^ realRhoK26 * (realRhoR26 - 1)) ^ 2 ∧
    0 ≤ realRhoTail26 := by
  decide +kernel

theorem realRhoBranch26_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK26, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable26.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK26 + 1 + r)‖) ≤ (realRhoTail26 : ℝ) :=
  realRhoBranch_from_parts realRhoPq26 realRhoK26 realRhoR26 realRhoB26 realRhoMP26 realRhoTail26
    realRhoCover26 realRhoTable26 realRhoParams26_ok realRhoCover26_ok realRhoTable26_ok realRhoTable26_len

private theorem realRhoParams27_ok :
    (1 : ℚ) < realRhoR27 ∧ 0 ≤ realRhoB27 ∧ realRhoB27 < 1 ∧ 0 ≤ realRhoMP27 ∧
    (realRhoPq27.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq27.map fun t => |t.2| * realRhoR27 ^ t.1).sum ≤ realRhoMP27 ∧
    ((piHiQ / 4) * realRhoMP27) ^ 2 ≤ (1 - realRhoB27) * (realRhoTail27 * realRhoR27 ^ realRhoK27 * (realRhoR27 - 1)) ^ 2 ∧
    0 ≤ realRhoTail27 := by
  decide +kernel

theorem realRhoBranch27_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK27, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable27.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK27 + 1 + r)‖) ≤ (realRhoTail27 : ℝ) :=
  realRhoBranch_from_parts realRhoPq27 realRhoK27 realRhoR27 realRhoB27 realRhoMP27 realRhoTail27
    realRhoCover27 realRhoTable27 realRhoParams27_ok realRhoCover27_ok realRhoTable27_ok realRhoTable27_len

private theorem realRhoParams28_ok :
    (1 : ℚ) < realRhoR28 ∧ 0 ≤ realRhoB28 ∧ realRhoB28 < 1 ∧ 0 ≤ realRhoMP28 ∧
    (realRhoPq28.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq28.map fun t => |t.2| * realRhoR28 ^ t.1).sum ≤ realRhoMP28 ∧
    ((piHiQ / 4) * realRhoMP28) ^ 2 ≤ (1 - realRhoB28) * (realRhoTail28 * realRhoR28 ^ realRhoK28 * (realRhoR28 - 1)) ^ 2 ∧
    0 ≤ realRhoTail28 := by
  decide +kernel

theorem realRhoBranch28_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK28, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable28.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK28 + 1 + r)‖) ≤ (realRhoTail28 : ℝ) :=
  realRhoBranch_from_parts realRhoPq28 realRhoK28 realRhoR28 realRhoB28 realRhoMP28 realRhoTail28
    realRhoCover28 realRhoTable28 realRhoParams28_ok realRhoCover28_ok realRhoTable28_ok realRhoTable28_len

private theorem realRhoParams29_ok :
    (1 : ℚ) < realRhoR29 ∧ 0 ≤ realRhoB29 ∧ realRhoB29 < 1 ∧ 0 ≤ realRhoMP29 ∧
    (realRhoPq29.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq29.map fun t => |t.2| * realRhoR29 ^ t.1).sum ≤ realRhoMP29 ∧
    ((piHiQ / 4) * realRhoMP29) ^ 2 ≤ (1 - realRhoB29) * (realRhoTail29 * realRhoR29 ^ realRhoK29 * (realRhoR29 - 1)) ^ 2 ∧
    0 ≤ realRhoTail29 := by
  decide +kernel

theorem realRhoBranch29_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK29, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable29.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK29 + 1 + r)‖) ≤ (realRhoTail29 : ℝ) :=
  realRhoBranch_from_parts realRhoPq29 realRhoK29 realRhoR29 realRhoB29 realRhoMP29 realRhoTail29
    realRhoCover29 realRhoTable29 realRhoParams29_ok realRhoCover29_ok realRhoTable29_ok realRhoTable29_len

private theorem realRhoParams30_ok :
    (1 : ℚ) < realRhoR30 ∧ 0 ≤ realRhoB30 ∧ realRhoB30 < 1 ∧ 0 ≤ realRhoMP30 ∧
    (realRhoPq30.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq30.map fun t => |t.2| * realRhoR30 ^ t.1).sum ≤ realRhoMP30 ∧
    ((piHiQ / 4) * realRhoMP30) ^ 2 ≤ (1 - realRhoB30) * (realRhoTail30 * realRhoR30 ^ realRhoK30 * (realRhoR30 - 1)) ^ 2 ∧
    0 ≤ realRhoTail30 := by
  decide +kernel

theorem realRhoBranch30_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK30, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable30.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK30 + 1 + r)‖) ≤ (realRhoTail30 : ℝ) :=
  realRhoBranch_from_parts realRhoPq30 realRhoK30 realRhoR30 realRhoB30 realRhoMP30 realRhoTail30
    realRhoCover30 realRhoTable30 realRhoParams30_ok realRhoCover30_ok realRhoTable30_ok realRhoTable30_len

private theorem realRhoParams31_ok :
    (1 : ℚ) < realRhoR31 ∧ 0 ≤ realRhoB31 ∧ realRhoB31 < 1 ∧ 0 ≤ realRhoMP31 ∧
    (realRhoPq31.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq31.map fun t => |t.2| * realRhoR31 ^ t.1).sum ≤ realRhoMP31 ∧
    ((piHiQ / 4) * realRhoMP31) ^ 2 ≤ (1 - realRhoB31) * (realRhoTail31 * realRhoR31 ^ realRhoK31 * (realRhoR31 - 1)) ^ 2 ∧
    0 ≤ realRhoTail31 := by
  decide +kernel

theorem realRhoBranch31_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK31, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable31.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK31 + 1 + r)‖) ≤ (realRhoTail31 : ℝ) :=
  realRhoBranch_from_parts realRhoPq31 realRhoK31 realRhoR31 realRhoB31 realRhoMP31 realRhoTail31
    realRhoCover31 realRhoTable31 realRhoParams31_ok realRhoCover31_ok realRhoTable31_ok realRhoTable31_len

private theorem realRhoParams32_ok :
    (1 : ℚ) < realRhoR32 ∧ 0 ≤ realRhoB32 ∧ realRhoB32 < 1 ∧ 0 ≤ realRhoMP32 ∧
    (realRhoPq32.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq32.map fun t => |t.2| * realRhoR32 ^ t.1).sum ≤ realRhoMP32 ∧
    ((piHiQ / 4) * realRhoMP32) ^ 2 ≤ (1 - realRhoB32) * (realRhoTail32 * realRhoR32 ^ realRhoK32 * (realRhoR32 - 1)) ^ 2 ∧
    0 ≤ realRhoTail32 := by
  decide +kernel

theorem realRhoBranch32_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK32, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable32.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK32 + 1 + r)‖) ≤ (realRhoTail32 : ℝ) :=
  realRhoBranch_from_parts realRhoPq32 realRhoK32 realRhoR32 realRhoB32 realRhoMP32 realRhoTail32
    realRhoCover32 realRhoTable32 realRhoParams32_ok realRhoCover32_ok realRhoTable32_ok realRhoTable32_len

private theorem realRhoParams33_ok :
    (1 : ℚ) < realRhoR33 ∧ 0 ≤ realRhoB33 ∧ realRhoB33 < 1 ∧ 0 ≤ realRhoMP33 ∧
    (realRhoPq33.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq33.map fun t => |t.2| * realRhoR33 ^ t.1).sum ≤ realRhoMP33 ∧
    ((piHiQ / 4) * realRhoMP33) ^ 2 ≤ (1 - realRhoB33) * (realRhoTail33 * realRhoR33 ^ realRhoK33 * (realRhoR33 - 1)) ^ 2 ∧
    0 ≤ realRhoTail33 := by
  decide +kernel

theorem realRhoBranch33_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK33, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable33.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK33 + 1 + r)‖) ≤ (realRhoTail33 : ℝ) :=
  realRhoBranch_from_parts realRhoPq33 realRhoK33 realRhoR33 realRhoB33 realRhoMP33 realRhoTail33
    realRhoCover33 realRhoTable33 realRhoParams33_ok realRhoCover33_ok realRhoTable33_ok realRhoTable33_len

private theorem realRhoParams34_ok :
    (1 : ℚ) < realRhoR34 ∧ 0 ≤ realRhoB34 ∧ realRhoB34 < 1 ∧ 0 ≤ realRhoMP34 ∧
    (realRhoPq34.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq34.map fun t => |t.2| * realRhoR34 ^ t.1).sum ≤ realRhoMP34 ∧
    ((piHiQ / 4) * realRhoMP34) ^ 2 ≤ (1 - realRhoB34) * (realRhoTail34 * realRhoR34 ^ realRhoK34 * (realRhoR34 - 1)) ^ 2 ∧
    0 ≤ realRhoTail34 := by
  decide +kernel

theorem realRhoBranch34_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK34, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable34.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK34 + 1 + r)‖) ≤ (realRhoTail34 : ℝ) :=
  realRhoBranch_from_parts realRhoPq34 realRhoK34 realRhoR34 realRhoB34 realRhoMP34 realRhoTail34
    realRhoCover34 realRhoTable34 realRhoParams34_ok realRhoCover34_ok realRhoTable34_ok realRhoTable34_len

private theorem realRhoParams35_ok :
    (1 : ℚ) < realRhoR35 ∧ 0 ≤ realRhoB35 ∧ realRhoB35 < 1 ∧ 0 ≤ realRhoMP35 ∧
    (realRhoPq35.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq35.map fun t => |t.2| * realRhoR35 ^ t.1).sum ≤ realRhoMP35 ∧
    ((piHiQ / 4) * realRhoMP35) ^ 2 ≤ (1 - realRhoB35) * (realRhoTail35 * realRhoR35 ^ realRhoK35 * (realRhoR35 - 1)) ^ 2 ∧
    0 ≤ realRhoTail35 := by
  decide +kernel

theorem realRhoBranch35_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK35, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable35.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK35 + 1 + r)‖) ≤ (realRhoTail35 : ℝ) :=
  realRhoBranch_from_parts realRhoPq35 realRhoK35 realRhoR35 realRhoB35 realRhoMP35 realRhoTail35
    realRhoCover35 realRhoTable35 realRhoParams35_ok realRhoCover35_ok realRhoTable35_ok realRhoTable35_len

private theorem realRhoParams36_ok :
    (1 : ℚ) < realRhoR36 ∧ 0 ≤ realRhoB36 ∧ realRhoB36 < 1 ∧ 0 ≤ realRhoMP36 ∧
    (realRhoPq36.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq36.map fun t => |t.2| * realRhoR36 ^ t.1).sum ≤ realRhoMP36 ∧
    ((piHiQ / 4) * realRhoMP36) ^ 2 ≤ (1 - realRhoB36) * (realRhoTail36 * realRhoR36 ^ realRhoK36 * (realRhoR36 - 1)) ^ 2 ∧
    0 ≤ realRhoTail36 := by
  decide +kernel

theorem realRhoBranch36_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK36, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable36.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK36 + 1 + r)‖) ≤ (realRhoTail36 : ℝ) :=
  realRhoBranch_from_parts realRhoPq36 realRhoK36 realRhoR36 realRhoB36 realRhoMP36 realRhoTail36
    realRhoCover36 realRhoTable36 realRhoParams36_ok realRhoCover36_ok realRhoTable36_ok realRhoTable36_len

private theorem realRhoParams37_ok :
    (1 : ℚ) < realRhoR37 ∧ 0 ≤ realRhoB37 ∧ realRhoB37 < 1 ∧ 0 ≤ realRhoMP37 ∧
    (realRhoPq37.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq37.map fun t => |t.2| * realRhoR37 ^ t.1).sum ≤ realRhoMP37 ∧
    ((piHiQ / 4) * realRhoMP37) ^ 2 ≤ (1 - realRhoB37) * (realRhoTail37 * realRhoR37 ^ realRhoK37 * (realRhoR37 - 1)) ^ 2 ∧
    0 ≤ realRhoTail37 := by
  decide +kernel

theorem realRhoBranch37_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK37, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable37.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK37 + 1 + r)‖) ≤ (realRhoTail37 : ℝ) :=
  realRhoBranch_from_parts realRhoPq37 realRhoK37 realRhoR37 realRhoB37 realRhoMP37 realRhoTail37
    realRhoCover37 realRhoTable37 realRhoParams37_ok realRhoCover37_ok realRhoTable37_ok realRhoTable37_len

private theorem realRhoParams38_ok :
    (1 : ℚ) < realRhoR38 ∧ 0 ≤ realRhoB38 ∧ realRhoB38 < 1 ∧ 0 ≤ realRhoMP38 ∧
    (realRhoPq38.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq38.map fun t => |t.2| * realRhoR38 ^ t.1).sum ≤ realRhoMP38 ∧
    ((piHiQ / 4) * realRhoMP38) ^ 2 ≤ (1 - realRhoB38) * (realRhoTail38 * realRhoR38 ^ realRhoK38 * (realRhoR38 - 1)) ^ 2 ∧
    0 ≤ realRhoTail38 := by
  decide +kernel

theorem realRhoBranch38_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK38, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable38.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK38 + 1 + r)‖) ≤ (realRhoTail38 : ℝ) :=
  realRhoBranch_from_parts realRhoPq38 realRhoK38 realRhoR38 realRhoB38 realRhoMP38 realRhoTail38
    realRhoCover38 realRhoTable38 realRhoParams38_ok realRhoCover38_ok realRhoTable38_ok realRhoTable38_len

private theorem realRhoParams39_ok :
    (1 : ℚ) < realRhoR39 ∧ 0 ≤ realRhoB39 ∧ realRhoB39 < 1 ∧ 0 ≤ realRhoMP39 ∧
    (realRhoPq39.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq39.map fun t => |t.2| * realRhoR39 ^ t.1).sum ≤ realRhoMP39 ∧
    ((piHiQ / 4) * realRhoMP39) ^ 2 ≤ (1 - realRhoB39) * (realRhoTail39 * realRhoR39 ^ realRhoK39 * (realRhoR39 - 1)) ^ 2 ∧
    0 ≤ realRhoTail39 := by
  decide +kernel

theorem realRhoBranch39_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK39, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable39.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK39 + 1 + r)‖) ≤ (realRhoTail39 : ℝ) :=
  realRhoBranch_from_parts realRhoPq39 realRhoK39 realRhoR39 realRhoB39 realRhoMP39 realRhoTail39
    realRhoCover39 realRhoTable39 realRhoParams39_ok realRhoCover39_ok realRhoTable39_ok realRhoTable39_len

private theorem realRhoParams40_ok :
    (1 : ℚ) < realRhoR40 ∧ 0 ≤ realRhoB40 ∧ realRhoB40 < 1 ∧ 0 ≤ realRhoMP40 ∧
    (realRhoPq40.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq40.map fun t => |t.2| * realRhoR40 ^ t.1).sum ≤ realRhoMP40 ∧
    ((piHiQ / 4) * realRhoMP40) ^ 2 ≤ (1 - realRhoB40) * (realRhoTail40 * realRhoR40 ^ realRhoK40 * (realRhoR40 - 1)) ^ 2 ∧
    0 ≤ realRhoTail40 := by
  decide +kernel

theorem realRhoBranch40_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK40, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable40.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK40 + 1 + r)‖) ≤ (realRhoTail40 : ℝ) :=
  realRhoBranch_from_parts realRhoPq40 realRhoK40 realRhoR40 realRhoB40 realRhoMP40 realRhoTail40
    realRhoCover40 realRhoTable40 realRhoParams40_ok realRhoCover40_ok realRhoTable40_ok realRhoTable40_len

private theorem realRhoParams41_ok :
    (1 : ℚ) < realRhoR41 ∧ 0 ≤ realRhoB41 ∧ realRhoB41 < 1 ∧ 0 ≤ realRhoMP41 ∧
    (realRhoPq41.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq41.map fun t => |t.2| * realRhoR41 ^ t.1).sum ≤ realRhoMP41 ∧
    ((piHiQ / 4) * realRhoMP41) ^ 2 ≤ (1 - realRhoB41) * (realRhoTail41 * realRhoR41 ^ realRhoK41 * (realRhoR41 - 1)) ^ 2 ∧
    0 ≤ realRhoTail41 := by
  decide +kernel

theorem realRhoBranch41_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK41, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable41.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK41 + 1 + r)‖) ≤ (realRhoTail41 : ℝ) :=
  realRhoBranch_from_parts realRhoPq41 realRhoK41 realRhoR41 realRhoB41 realRhoMP41 realRhoTail41
    realRhoCover41 realRhoTable41 realRhoParams41_ok realRhoCover41_ok realRhoTable41_ok realRhoTable41_len

private theorem realRhoParams42_ok :
    (1 : ℚ) < realRhoR42 ∧ 0 ≤ realRhoB42 ∧ realRhoB42 < 1 ∧ 0 ≤ realRhoMP42 ∧
    (realRhoPq42.map fun t => |t.2|).sum ≤ 1 ∧
    (realRhoPq42.map fun t => |t.2| * realRhoR42 ^ t.1).sum ≤ realRhoMP42 ∧
    ((piHiQ / 4) * realRhoMP42) ^ 2 ≤ (1 - realRhoB42) * (realRhoTail42 * realRhoR42 ^ realRhoK42 * (realRhoR42 - 1)) ^ 2 ∧
    0 ≤ realRhoTail42 := by
  decide +kernel

theorem realRhoBranch42_cert :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ realRhoK42, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (realRhoTable42.getD r (0, 0)) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (realRhoK42 + 1 + r)‖) ≤ (realRhoTail42 : ℝ) :=
  realRhoBranch_from_parts realRhoPq42 realRhoK42 realRhoR42 realRhoB42 realRhoMP42 realRhoTail42
    realRhoCover42 realRhoTable42 realRhoParams42_ok realRhoCover42_ok realRhoTable42_ok realRhoTable42_len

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

private theorem mixW_sum_le_one : (∑ b : Fin 45, mixW b) ≤ 1 := by decide +kernel

private lemma list_foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (l : List α) (init : α) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih => simp [List.foldl_cons, List.sum_cons, ih, add_assoc]

private lemma mixQMixIvl_eq (r : ℕ) :
    (∑ b : Fin 45, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)) =
    mixQMixIvlList r := by
  have hfold : ∀ (l : List (Fin 45)) (acc : ℤ × ℤ),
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
      ∑ b : Fin 45, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)
    let headAbsHi : ℤ := ∑ r ∈ Finset.Icc 1 360, dyAbsHi (qMixIvl r)
    let tailHi : ℤ := ∑ b : Fin 45, (dyOfRat (mixW b * mixTail b)).2
    let denomLo : ℤ := (qMixIvl 0).1 - headAbsHi - tailHi
    (0 : ℤ) < denomLo ∧ (5000000 : ℚ) * (dyScale : ℚ) ≤ (7024483 : ℚ) * (denomLo : ℚ) := by
  dsimp only
  have hq : ∀ r, (∑ b : Fin 45, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)) = mixQMixIvlList r := mixQMixIvl_eq
  have hhead : (∑ r ∈ Finset.Icc 1 360, dyAbsHi (∑ b : Fin 45, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0))) = mixHeadAbsHiList := by
    simp_rw [hq]
    rw [mixHeadAbsHiList, list_foldl_add_eq_sum, zero_add]
    have hIcc : Finset.Icc 1 360 = (Finset.range 360).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega), sum_range_eq_list_sum]
  have htail : (∑ b : Fin 45, (dyOfRat (mixW b * mixTail b)).2) = mixTailHiList := by
    rw [mixTailHiList, list_foldl_add_eq_sum, zero_add, Fin.sum_univ_def]
  rw [hq 0, hhead, htail]
  exact mixMasterList_ok

theorem complex_grothendieck_hilbertSup_bound {m n : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ)
    (hA : BilinearBound m n A M) :
    hilbertSup m n A ≤ ((7024483 : ℝ) / 5000000) * M := by
  obtain ⟨q0, hk0, hh0, hs0, ht0⟩ := realRhoBranch0_cert
  obtain ⟨q1, hk1, hh1, hs1, ht1⟩ := realRhoBranch1_cert
  obtain ⟨q2, hk2, hh2, hs2, ht2⟩ := realRhoBranch2_cert
  obtain ⟨q3, hk3, hh3, hs3, ht3⟩ := realRhoBranch3_cert
  obtain ⟨q4, hk4, hh4, hs4, ht4⟩ := realRhoBranch4_cert
  obtain ⟨q5, hk5, hh5, hs5, ht5⟩ := realRhoBranch5_cert
  obtain ⟨q6, hk6, hh6, hs6, ht6⟩ := realRhoBranch6_cert
  obtain ⟨q7, hk7, hh7, hs7, ht7⟩ := realRhoBranch7_cert
  obtain ⟨q8, hk8, hh8, hs8, ht8⟩ := realRhoBranch8_cert
  obtain ⟨q9, hk9, hh9, hs9, ht9⟩ := realRhoBranch9_cert
  obtain ⟨q10, hk10, hh10, hs10, ht10⟩ := realRhoBranch10_cert
  obtain ⟨q11, hk11, hh11, hs11, ht11⟩ := realRhoBranch11_cert
  obtain ⟨q12, hk12, hh12, hs12, ht12⟩ := realRhoBranch12_cert
  obtain ⟨q13, hk13, hh13, hs13, ht13⟩ := realRhoBranch13_cert
  obtain ⟨q14, hk14, hh14, hs14, ht14⟩ := realRhoBranch14_cert
  obtain ⟨q15, hk15, hh15, hs15, ht15⟩ := realRhoBranch15_cert
  obtain ⟨q16, hk16, hh16, hs16, ht16⟩ := realRhoBranch16_cert
  obtain ⟨q17, hk17, hh17, hs17, ht17⟩ := realRhoBranch17_cert
  obtain ⟨q18, hk18, hh18, hs18, ht18⟩ := realRhoBranch18_cert
  obtain ⟨q19, hk19, hh19, hs19, ht19⟩ := realRhoBranch19_cert
  obtain ⟨q20, hk20, hh20, hs20, ht20⟩ := realRhoBranch20_cert
  obtain ⟨q21, hk21, hh21, hs21, ht21⟩ := realRhoBranch21_cert
  obtain ⟨q22, hk22, hh22, hs22, ht22⟩ := realRhoBranch22_cert
  obtain ⟨q23, hk23, hh23, hs23, ht23⟩ := realRhoBranch23_cert
  obtain ⟨q24, hk24, hh24, hs24, ht24⟩ := realRhoBranch24_cert
  obtain ⟨q25, hk25, hh25, hs25, ht25⟩ := realRhoBranch25_cert
  obtain ⟨q26, hk26, hh26, hs26, ht26⟩ := realRhoBranch26_cert
  obtain ⟨q27, hk27, hh27, hs27, ht27⟩ := realRhoBranch27_cert
  obtain ⟨q28, hk28, hh28, hs28, ht28⟩ := realRhoBranch28_cert
  obtain ⟨q29, hk29, hh29, hs29, ht29⟩ := realRhoBranch29_cert
  obtain ⟨q30, hk30, hh30, hs30, ht30⟩ := realRhoBranch30_cert
  obtain ⟨q31, hk31, hh31, hs31, ht31⟩ := realRhoBranch31_cert
  obtain ⟨q32, hk32, hh32, hs32, ht32⟩ := realRhoBranch32_cert
  obtain ⟨q33, hk33, hh33, hs33, ht33⟩ := realRhoBranch33_cert
  obtain ⟨q34, hk34, hh34, hs34, ht34⟩ := realRhoBranch34_cert
  obtain ⟨q35, hk35, hh35, hs35, ht35⟩ := realRhoBranch35_cert
  obtain ⟨q36, hk36, hh36, hs36, ht36⟩ := realRhoBranch36_cert
  obtain ⟨q37, hk37, hh37, hs37, ht37⟩ := realRhoBranch37_cert
  obtain ⟨q38, hk38, hh38, hs38, ht38⟩ := realRhoBranch38_cert
  obtain ⟨q39, hk39, hh39, hs39, ht39⟩ := realRhoBranch39_cert
  obtain ⟨q40, hk40, hh40, hs40, ht40⟩ := realRhoBranch40_cert
  obtain ⟨q41, hk41, hh41, hs41, ht41⟩ := realRhoBranch41_cert
  obtain ⟨q42, hk42, hh42, hs42, ht42⟩ := realRhoBranch42_cert
  obtain ⟨q43, hk43, hh43, hs43, ht43⟩ := zqBranch0_cert
  obtain ⟨q44, hk44, hh44, hs44, ht44⟩ := zqBranch1_cert
  let q : Fin 45 → ℕ → ℂ := fun b =>
    match b.val with
    | 0 => q0
    | 1 => q1
    | 2 => q2
    | 3 => q3
    | 4 => q4
    | 5 => q5
    | 6 => q6
    | 7 => q7
    | 8 => q8
    | 9 => q9
    | 10 => q10
    | 11 => q11
    | 12 => q12
    | 13 => q13
    | 14 => q14
    | 15 => q15
    | 16 => q16
    | 17 => q17
    | 18 => q18
    | 19 => q19
    | 20 => q20
    | 21 => q21
    | 22 => q22
    | 23 => q23
    | 24 => q24
    | 25 => q25
    | 26 => q26
    | 27 => q27
    | 28 => q28
    | 29 => q29
    | 30 => q30
    | 31 => q31
    | 32 => q32
    | 33 => q33
    | 34 => q34
    | 35 => q35
    | 36 => q36
    | 37 => q37
    | 38 => q38
    | 39 => q39
    | 40 => q40
    | 41 => q41
    | 42 => q42
    | 43 => q43
    | _ => q44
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
    · exact hh10
    · exact hh11
    · exact hh12
    · exact hh13
    · exact hh14
    · exact hh15
    · exact hh16
    · exact hh17
    · exact hh18
    · exact hh19
    · exact hh20
    · exact hh21
    · exact hh22
    · exact hh23
    · exact hh24
    · exact hh25
    · exact hh26
    · exact hh27
    · exact hh28
    · exact hh29
    · exact hh30
    · exact hh31
    · exact hh32
    · exact hh33
    · exact hh34
    · exact hh35
    · exact hh36
    · exact hh37
    · exact hh38
    · exact hh39
    · exact hh40
    · exact hh41
    · exact hh42
    · exact hh43
    · exact hh44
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
    · exact hs10
    · exact hs11
    · exact hs12
    · exact hs13
    · exact hs14
    · exact hs15
    · exact hs16
    · exact hs17
    · exact hs18
    · exact hs19
    · exact hs20
    · exact hs21
    · exact hs22
    · exact hs23
    · exact hs24
    · exact hs25
    · exact hs26
    · exact hs27
    · exact hs28
    · exact hs29
    · exact hs30
    · exact hs31
    · exact hs32
    · exact hs33
    · exact hs34
    · exact hs35
    · exact hs36
    · exact hs37
    · exact hs38
    · exact hs39
    · exact hs40
    · exact hs41
    · exact hs42
    · exact hs43
    · exact hs44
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
    · exact ht10
    · exact ht11
    · exact ht12
    · exact ht13
    · exact ht14
    · exact ht15
    · exact ht16
    · exact ht17
    · exact ht18
    · exact ht19
    · exact ht20
    · exact ht21
    · exact ht22
    · exact ht23
    · exact ht24
    · exact ht25
    · exact ht26
    · exact ht27
    · exact ht28
    · exact ht29
    · exact ht30
    · exact ht31
    · exact ht32
    · exact ht33
    · exact ht34
    · exact ht35
    · exact ht36
    · exact ht37
    · exact ht38
    · exact ht39
    · exact ht40
    · exact ht41
    · exact ht42
    · exact ht43
    · exact ht44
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
    · exact hk10
    · exact hk11
    · exact hk12
    · exact hk13
    · exact hk14
    · exact hk15
    · exact hk16
    · exact hk17
    · exact hk18
    · exact hk19
    · exact hk20
    · exact hk21
    · exact hk22
    · exact hk23
    · exact hk24
    · exact hk25
    · exact hk26
    · exact hk27
    · exact hk28
    · exact hk29
    · exact hk30
    · exact hk31
    · exact hk32
    · exact hk33
    · exact hk34
    · exact hk35
    · exact hk36
    · exact hk37
    · exact hk38
    · exact hk39
    · exact hk40
    · exact hk41
    · exact hk42
    · exact hk43
    · exact hk44
  have hres := master_mixture_bound 360 mixW mixW_nonneg mixW_sum_le_one mixK mixK_le_360 q mixTbl mixTail
    mixTail_nonneg hhead hsum htail hker 7024483 5000000 (by norm_num) (by norm_num) mixMaster_ok A M hA
  simpa using hres

end ComplexGrothendieckUB
