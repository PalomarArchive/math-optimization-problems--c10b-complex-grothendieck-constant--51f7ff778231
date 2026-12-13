module

public import ComplexGrothendieckUB.RealRhoCert0
public import ComplexGrothendieckUB.RealRhoCert1
public import ComplexGrothendieckUB.RealRhoCert2
public import ComplexGrothendieckUB.RealRhoCert3
public import ComplexGrothendieckUB.RealRhoCert4
public import ComplexGrothendieckUB.RealRhoCert5
public import ComplexGrothendieckUB.RealRhoCert6
public import ComplexGrothendieckUB.ZeroQuadCert0
public import ComplexGrothendieckUB.ZeroQuadCert1
public import ComplexGrothendieckUB.ZeroQuadCert2


@[expose] public section

namespace ComplexGrothendieckUB

def mixW (b : Fin 10) : ℚ :=
  match b.val with
  | 0 => mkRat 196914824569 200000000000
  | 1 => mkRat 1269327049 125000000000
  | 2 => mkRat 844578223 200000000000
  | 3 => mkRat 124293611 200000000000
  | 4 => mkRat 118569367 1000000000000
  | 5 => mkRat 2381327 250000000000
  | 6 => mkRat 7886489 500000000000
  | 7 => mkRat 8480493 1000000000000
  | 8 => mkRat 206406767 1000000000000
  | _ => mkRat 2725867 40000000000

def mixK (b : Fin 10) : ℕ :=
  match b.val with
  | 0 => realRhoK0
  | 1 => realRhoK1
  | 2 => realRhoK2
  | 3 => realRhoK3
  | 4 => realRhoK4
  | 5 => realRhoK5
  | 6 => realRhoK6
  | _ => 360

def mixTbl (b : Fin 10) : List (ℤ × ℤ) :=
  match b.val with
  | 0 => realRhoTable0
  | 1 => realRhoTable1
  | 2 => realRhoTable2
  | 3 => realRhoTable3
  | 4 => realRhoTable4
  | 5 => realRhoTable5
  | 6 => realRhoTable6
  | 7 => zqTable0
  | 8 => zqTable1
  | _ => zqTable2

def mixTail (b : Fin 10) : ℚ :=
  match b.val with
  | 0 => realRhoTail0
  | 1 => realRhoTail1
  | 2 => realRhoTail2
  | 3 => realRhoTail3
  | 4 => realRhoTail4
  | 5 => realRhoTail5
  | 6 => realRhoTail6
  | 7 => zqTail0
  | 8 => zqTail1
  | _ => zqTail2

private theorem mixW_nonneg : ∀ b : Fin 10, 0 ≤ mixW b := by decide +kernel
private theorem mixW_sum_le_one : (∑ b : Fin 10, mixW b) ≤ 1 := by decide +kernel
private theorem mixK_le_360 : ∀ b : Fin 10, mixK b ≤ 360 := by decide +kernel
private theorem mixTail_nonneg : ∀ b : Fin 10, 0 ≤ mixTail b := by decide +kernel

private theorem mixMaster_ok :
    let qMixIvl : ℕ → ℤ × ℤ := fun r =>
      ∑ b : Fin 10, if r ≤ mixK b then dyMul (dyOfRat (mixW b)) ((mixTbl b).getD r (0, 0)) else (0, 0)
    let headAbsHi : ℤ := ∑ r ∈ Finset.Icc 1 360, dyAbsHi (qMixIvl r)
    let tailHi : ℤ := ∑ b : Fin 10, (dyOfRat (mixW b * mixTail b)).2
    let denomLo : ℤ := (qMixIvl 0).1 - headAbsHi - tailHi
    (0 : ℤ) < denomLo ∧ (500000 : ℚ) * (dyScale : ℚ) ≤ (702449 : ℚ) * (denomLo : ℚ) := by
  decide +kernel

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
