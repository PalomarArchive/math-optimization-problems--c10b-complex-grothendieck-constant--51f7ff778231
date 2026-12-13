module

public import ComplexGrothendieckUB.CertVerifiers


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology Polynomial


def dyZqRLit (k : Fin 9) : ℤ × ℤ := match k.val with
  | 0 => (71113283506742892629775, 71113283506742892629776)
  | 1 => (134325091068292130522908, 134325091068292130522909)
  | 2 => (241785163922925834941235, 241785163922925834941236)
  | 3 => (402975273204876391568725, 402975273204876391568726)
  | 4 => (604462909807314587353088, 604462909807314587353088)
  | 5 => (805950546409752783137450, 805950546409752783137451)
  | 6 => (967140655691703339764940, 967140655691703339764941)
  | 7 => (1074600728546337044183267, 1074600728546337044183268)
  | _ => (1137812536107886282076400, 1137812536107886282076401)

def dyZqRList : List (ℤ × ℤ) :=
  [dyZqRLit 0, dyZqRLit 1, dyZqRLit 2, dyZqRLit 3, dyZqRLit 4,
   dyZqRLit 5, dyZqRLit 6, dyZqRLit 7, dyZqRLit 8]

def dyZqI1Pow2Lit (k : Fin 9) : ℤ × ℤ := match k.val with
  | 0 => (1070882386925069441954259, 1070882386925069441954260)
  | 1 => (955200647596744039274015, 955200647596744039274016)
  | 2 => (773712524553362671811952, 773712524553362671811953)
  | 3 => (537300364273168522091633, 537300364273168522091634)
  | 4 => (302231454903657293676544, 302231454903657293676544)
  | 5 => (134325091068292130522908, 134325091068292130522909)
  | 6 => (48357032784585166988247, 48357032784585166988248)
  | 7 => (14925010118699125613656, 14925010118699125613657)
  | _ => (4183134323926052507633, 4183134323926052507634)

def dyZqI1Pow4Lit (k : Fin 9) : ℤ × ℤ := match k.val with
  | 0 => (948601699144698190796852, 948601699144698190796853)
  | 1 => (754726437607303932265888, 754726437607303932265889)
  | 2 => (495176015714152109959649, 495176015714152109959650)
  | 3 => (238800161899186009818503, 238800161899186009818504)
  | 4 => (75557863725914323419136, 75557863725914323419136)
  | 5 => (14925010118699125613656, 14925010118699125613657)
  | 6 => (1934281311383406679529, 1934281311383406679530)
  | 7 => (184259384181470686588, 184259384181470686589)
  | _ => (14474513231578036358, 14474513231578036359)

def dyZqI1Pow6Lit (k : Fin 9) : ℤ × ℤ := match k.val with
  | 0 => (840283858065891822989599, 840283858065891822989600)
  | 1 => (596327061813178415617492, 596327061813178415617493)
  | 2 => (316912650057057350374175, 316912650057057350374176)
  | 3 => (106133405288527115474890, 106133405288527115474891)
  | 4 => (18889465931478580854784, 18889465931478580854784)
  | 5 => (1658334457633236179295, 1658334457633236179296)
  | 6 => (77371252455336267181, 77371252455336267182)
  | 7 => (2274807212116922056, 2274807212116922057)
  | _ => (50084820870512236, 50084820870512237)

private lemma dyZqRLit_eq : ∀ k : Fin 9, dyZqRLit k = dyOfRat (((2 : ℚ) ^ k.val / 16) / (1 + (2 : ℚ) ^ k.val / 16)) := by
  decide +kernel
private lemma dyZqI1Pow2Lit_eq : ∀ k : Fin 9, dyZqI1Pow2Lit k = dyOfRat ((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 2) := by
  decide +kernel
private lemma dyZqI1Pow4Lit_eq : ∀ k : Fin 9, dyZqI1Pow4Lit k = dyOfRat ((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 4) := by
  decide +kernel
private lemma dyZqI1Pow6Lit_eq : ∀ k : Fin 9, dyZqI1Pow6Lit k = dyOfRat ((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 6) := by
  decide +kernel

lemma dyZqRLit_sound (k : Fin 9) : dyContains (dyZqRLit k) (zqLam k / (1 + zqLam k)) := by
  rw [dyZqRLit_eq k]
  simpa [zqLam] using dyOfRat_sound (((2 : ℚ) ^ k.val / 16) / (1 + (2 : ℚ) ^ k.val / 16))

lemma dyZqI1Pow2Lit_sound (k : Fin 9) : dyContains (dyZqI1Pow2Lit k) ((1 / (1 + zqLam k)) ^ 2) := by
  rw [dyZqI1Pow2Lit_eq k]
  have h := dyOfRat_sound ((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 2)
  have heq : (((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 2 : ℚ) : ℝ) = (1 / (1 + zqLam k)) ^ 2 := by
    unfold zqLam; push_cast; rfl
  rwa [heq] at h

lemma dyZqI1Pow4Lit_sound (k : Fin 9) : dyContains (dyZqI1Pow4Lit k) ((1 / (1 + zqLam k)) ^ 4) := by
  rw [dyZqI1Pow4Lit_eq k]
  have h := dyOfRat_sound ((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 4)
  have heq : (((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 4 : ℚ) : ℝ) = (1 / (1 + zqLam k)) ^ 4 := by
    unfold zqLam; push_cast; rfl
  rwa [heq] at h

lemma dyZqI1Pow6Lit_sound (k : Fin 9) : dyContains (dyZqI1Pow6Lit k) ((1 / (1 + zqLam k)) ^ 6) := by
  rw [dyZqI1Pow6Lit_eq k]
  have h := dyOfRat_sound ((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 6)
  have heq : (((1 / (1 + (2 : ℚ) ^ k.val / 16)) ^ 6 : ℚ) : ℝ) = (1 / (1 + zqLam k)) ^ 6 := by
    unfold zqLam; push_cast; rfl
  rwa [heq] at h

def dyOfInt (m : ℤ) : ℤ × ℤ := (m * dyScale, m * dyScale)

lemma dyOfInt_sound (m : ℤ) : dyContains (dyOfInt m) (m : ℝ) := by
  simp [dyContains, dyOfInt]

def dyZqPsiTriple (k : Fin 9) (n : ℕ) (rPrev2 rPrev1 rCur : ℤ × ℤ) :
    (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  let lam : ℚ := (2 : ℚ) ^ k.val / 16
  let p0 := dyMul rCur (dyZqI1Pow2Lit k)
  let p1 := match n with
    | 0 => dyOfRat (2 / (1 + lam) ^ 3)
    | m + 1 =>
        let q1 := dySub (dyScaleInt 2 (dyZqLamLit k)) (dyOfInt ((m + 1 : ℕ) : ℤ))
        dyMul q1 (dyMul rPrev1 (dyZqI1Pow4Lit k))
  let p2 := match n with
    | 0 => dyOfRat (6 / (1 + lam) ^ 4)
    | 1 => dyOfRat ((6 * lam - 6) / (1 + lam) ^ 5)
    | m + 2 =>
        let m2 : ℤ := ((m + 2 : ℕ) : ℤ)
        let m1 : ℤ := ((m + 1 : ℕ) : ℤ)
        let q2 := dyAdd (dySub (dyScaleInt 3 (dyDivPosInt 2 (dyZq4Lam2Lit k)))
          (dyScaleInt (6 * m2) (dyZqLamLit k))) (dyOfInt (m2 * m1))
        dyMul q2 (dyMul rPrev2 (dyZqI1Pow6Lit k))
  (p0, p1, p2)

lemma dyZqPsiTriple_sound (k : Fin 9) (n : ℕ) {rPrev2 rPrev1 rCur : ℤ × ℤ}
    (hcur : dyContains rCur ((zqLam k / (1 + zqLam k)) ^ n))
    (h1 : 1 ≤ n → dyContains rPrev1 ((zqLam k / (1 + zqLam k)) ^ (n - 1)))
    (h2 : 2 ≤ n → dyContains rPrev2 ((zqLam k / (1 + zqLam k)) ^ (n - 2))) :
    dyContains (dyZqPsiTriple k n rPrev2 rPrev1 rCur).1 (psi0 (zqLam k) n) ∧
    dyContains (dyZqPsiTriple k n rPrev2 rPrev1 rCur).2.1 (psi1 (zqLam k) n) ∧
    dyContains (dyZqPsiTriple k n rPrev2 rPrev1 rCur).2.2 (psi2 (zqLam k) n) := by
  have h1l : (1 + zqLam k) ≠ 0 := by linarith [zqLam_pos k]
  refine ⟨?_, ?_, ?_⟩
  · have h := dyMul_sound hcur (dyZqI1Pow2Lit_sound k)
    have heq : (zqLam k / (1 + zqLam k)) ^ n * (1 / (1 + zqLam k)) ^ 2 = psi0 (zqLam k) n := by
      unfold psi0; rw [div_pow, one_div, inv_pow, pow_add]; field_simp [h1l]
    rwa [heq] at h
  · cases n with
    | zero =>
      have h := dyOfRat_sound (2 / (1 + (2 : ℚ) ^ k.val / 16) ^ 3)
      have heq : ((2 / (1 + (2 : ℚ) ^ k.val / 16) ^ 3 : ℚ) : ℝ) = psi1 (zqLam k) 0 := by
        unfold psi1 zqLam; push_cast; rfl
      rw [heq] at h; simpa [dyZqPsiTriple] using h
    | succ m =>
      have hp := h1 (by omega)
      simp only [Nat.add_sub_cancel] at hp
      have hq1 := dySub_sound (dyScaleInt_sound 2 (dyZqLamLit_sound k)) (dyOfInt_sound ((m + 1 : ℕ) : ℤ))
      have h := dyMul_sound hq1 (dyMul_sound hp (dyZqI1Pow4Lit_sound k))
      have heq : (((2 : ℤ) : ℝ) * zqLam k - (((m + 1 : ℕ) : ℤ) : ℝ)) *
          ((zqLam k / (1 + zqLam k)) ^ m * (1 / (1 + zqLam k)) ^ 4) = psi1 (zqLam k) (m + 1) := by
        unfold psi1; push_cast; rw [div_pow, one_div, inv_pow, pow_add]; field_simp [h1l]
      rw [heq] at h
      exact h
  · cases n with
    | zero =>
      have h := dyOfRat_sound (6 / (1 + (2 : ℚ) ^ k.val / 16) ^ 4)
      have heq : ((6 / (1 + (2 : ℚ) ^ k.val / 16) ^ 4 : ℚ) : ℝ) = psi2 (zqLam k) 0 := by
        unfold psi2 zqLam; push_cast; rfl
      rw [heq] at h; simpa [dyZqPsiTriple] using h
    | succ m =>
      cases m with
      | zero =>
        have h := dyOfRat_sound ((6 * ((2 : ℚ) ^ k.val / 16) - 6) / (1 + (2 : ℚ) ^ k.val / 16) ^ 5)
        have heq : (((6 * ((2 : ℚ) ^ k.val / 16) - 6) / (1 + (2 : ℚ) ^ k.val / 16) ^ 5 : ℚ) : ℝ) = psi2 (zqLam k) 1 := by
          unfold psi2 zqLam; push_cast; rfl
        rw [heq] at h; simpa [dyZqPsiTriple] using h
      | succ m' =>
        have hp := h2 (by omega)
        have hsub : m' + 1 + 1 - 2 = m' := by omega
        rw [hsub] at hp
        let m2 : ℤ := ((m' + 2 : ℕ) : ℤ)
        let m1 : ℤ := ((m' + 1 : ℕ) : ℤ)
        have hq2 := dyAdd_sound (dySub_sound (dyScaleInt_sound 3 (dyDivPosInt_sound (by omega : (0 : ℤ) < 2) (dyZq4Lam2Lit_sound k)))
          (dyScaleInt_sound (6 * m2) (dyZqLamLit_sound k))) (dyOfInt_sound (m2 * m1))
        have h := dyMul_sound hq2 (dyMul_sound hp (dyZqI1Pow6Lit_sound k))
        have heq : (((3 : ℤ) : ℝ) * (4 * zqLam k ^ 2 / ((2 : ℤ) : ℝ)) - ((6 * m2 : ℤ) : ℝ) * zqLam k + ((m2 * m1 : ℤ) : ℝ)) *
            ((zqLam k / (1 + zqLam k)) ^ m' * (1 / (1 + zqLam k)) ^ 6) = psi2 (zqLam k) (m' + 2) := by
          unfold psi2; dsimp only [m2, m1]; push_cast
          rw [div_pow, one_div, inv_pow, pow_add]; field_simp [h1l]; ring
        rw [heq] at h
        exact h

def dyZqCoeffPair (cre cim : Fin 28 → ℤ × ℤ) (n : ℕ) (psiC : ℤ × ℤ)
    (rP2 rP1 rC : List (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let init : (ℤ × ℤ) × (ℤ × ℤ) := (dyMul (cre 0) psiC, dyMul (cim 0) psiC)
  (List.finRange 9).foldl (fun acc k =>
    let tri := dyZqPsiTriple k n (rP2.getD k.val (0, 0)) (rP1.getD k.val (0, 0)) (rC.getD k.val (0, 0))
    let p0 := tri.1; let p1 := tri.2.1; let p2 := tri.2.2
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    let rAcc := dyAdd acc.1 (dyAdd (dyMul (cre i1) p0) (dyAdd (dyMul (cre i2) p1) (dyMul (cre i3) p2)))
    let iAcc := dyAdd acc.2 (dyAdd (dyMul (cim i1) p0) (dyAdd (dyMul (cim i2) p1) (dyMul (cim i3) p2)))
    (rAcc, iAcc)) init

lemma dyZqCoeffPair_sound (cre cim : Fin 28 → ℚ) (cRe cIm : Fin 28 → ℤ × ℤ)
    (hcRe : ∀ i, dyContains (cRe i) (cre i : ℝ)) (hcIm : ∀ i, dyContains (cIm i) (cim i : ℝ))
    (n : ℕ) {psiC : ℤ × ℤ} (hpsiC : dyContains psiC (psiConst n))
    {rP2 rP1 rC : List (ℤ × ℤ)}
    (hcur : ∀ k : Fin 9, dyContains (rC.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ n))
    (h1 : 1 ≤ n → ∀ k : Fin 9, dyContains (rP1.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ (n - 1)))
    (h2 : 2 ≤ n → ∀ k : Fin 9, dyContains (rP2.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ (n - 2))) :
    let res := dyZqCoeffPair cRe cIm n psiC rP2 rP1 rC
    dyContains res.1 (zqCoeff (mkZqC cre cim) n).re ∧
    dyContains res.2 (zqCoeff (mkZqC cre cim) n).im := by
  let step : (ℤ × ℤ) × (ℤ × ℤ) → Fin 9 → (ℤ × ℤ) × (ℤ × ℤ) := fun acc k =>
    let tri := dyZqPsiTriple k n (rP2.getD k.val (0, 0)) (rP1.getD k.val (0, 0)) (rC.getD k.val (0, 0))
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    (dyAdd acc.1 (dyAdd (dyMul (cRe i1) tri.1) (dyAdd (dyMul (cRe i2) tri.2.1) (dyMul (cRe i3) tri.2.2))),
     dyAdd acc.2 (dyAdd (dyMul (cIm i1) tri.1) (dyAdd (dyMul (cIm i2) tri.2.1) (dyMul (cIm i3) tri.2.2))))
  let rTerm : Fin 9 → ℝ := fun k =>
    (cre ⟨1 + k.val, by omega⟩ : ℝ) * psi0 (zqLam k) n +
    ((cre ⟨10 + k.val, by omega⟩ : ℝ) * psi1 (zqLam k) n +
     (cre ⟨19 + k.val, by omega⟩ : ℝ) * psi2 (zqLam k) n)
  let iTerm : Fin 9 → ℝ := fun k =>
    (cim ⟨1 + k.val, by omega⟩ : ℝ) * psi0 (zqLam k) n +
    ((cim ⟨10 + k.val, by omega⟩ : ℝ) * psi1 (zqLam k) n +
     (cim ⟨19 + k.val, by omega⟩ : ℝ) * psi2 (zqLam k) n)
  have hfold : ∀ (l : List (Fin 9)) (acc : (ℤ × ℤ) × (ℤ × ℤ)) (rv iv : ℝ),
      dyContains acc.1 rv → dyContains acc.2 iv →
      dyContains (l.foldl step acc).1 (rv + (l.map rTerm).sum) ∧
      dyContains (l.foldl step acc).2 (iv + (l.map iTerm).sum) := by
    intro l
    induction l with
    | nil => intro acc rv iv hr hi; simpa using ⟨hr, hi⟩
    | cons k tl ih =>
      intro acc rv iv hr hi
      have ⟨hp0, hp1, hp2⟩ := dyZqPsiTriple_sound k n (hcur k) (fun h => h1 h k) (fun h => h2 h k)
      have hr' : dyContains (step acc k).1 (rv + rTerm k) :=
        dyAdd_sound hr (dyAdd_sound (dyMul_sound (hcRe _) hp0)
          (dyAdd_sound (dyMul_sound (hcRe _) hp1) (dyMul_sound (hcRe _) hp2)))
      have hi' : dyContains (step acc k).2 (iv + iTerm k) :=
        dyAdd_sound hi (dyAdd_sound (dyMul_sound (hcIm _) hp0)
          (dyAdd_sound (dyMul_sound (hcIm _) hp1) (dyMul_sound (hcIm _) hp2)))
      simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using
        ih (step acc k) (rv + rTerm k) (iv + iTerm k) hr' hi'
  have hmain := hfold (List.finRange 9) (dyMul (cRe 0) psiC, dyMul (cIm 0) psiC)
    ((cre 0 : ℝ) * psiConst n) ((cim 0 : ℝ) * psiConst n)
    (dyMul_sound (hcRe 0) hpsiC) (dyMul_sound (hcIm 0) hpsiC)
  have hre_eq : (zqCoeff (mkZqC cre cim) n).re =
      (cre 0 : ℝ) * psiConst n + ((List.finRange 9).map rTerm).sum := by
    unfold zqCoeff; rw [Complex.re_sum]
    have hpt : ∀ i : Fin 28, (mkZqC cre cim i * (zqPsiIdx i n : ℂ)).re = (cre i : ℝ) * zqPsiIdx i n := by
      intro i; simp [mkZqC]
    simp_rw [hpt]; rw [sum_fin28_eq]
    have hsum9 : ((List.finRange 9).map rTerm).sum = ∑ k : Fin 9, rTerm k := by rw [Fin.sum_univ_def]
    rw [hsum9]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : ¬ (1 + k.val = 0) := by omega
    have hk1' : 1 + k.val < 10 := by omega
    have hk2 : ¬ (10 + k.val = 0) := by omega
    have hk2a : ¬ (10 + k.val < 10) := by omega
    have hk2b : 10 + k.val < 19 := by omega
    have hk3 : ¬ (19 + k.val = 0) := by omega
    have hk3a : ¬ (19 + k.val < 10) := by omega
    have hk3b : ¬ (19 + k.val < 19) := by omega
    have hidx1 : (⟨1 + k.val - 1, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨10 + k.val - 10, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
    have hidx3 : (⟨19 + k.val - 19, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
    simp only [zqPsiIdx, rTerm, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
      hidx1, hidx2, hidx3]; ring
  have him_eq : (zqCoeff (mkZqC cre cim) n).im =
      (cim 0 : ℝ) * psiConst n + ((List.finRange 9).map iTerm).sum := by
    unfold zqCoeff; rw [Complex.im_sum]
    have hpt : ∀ i : Fin 28, (mkZqC cre cim i * (zqPsiIdx i n : ℂ)).im = (cim i : ℝ) * zqPsiIdx i n := by
      intro i; simp [mkZqC]
    simp_rw [hpt]; rw [sum_fin28_eq]
    have hsum9 : ((List.finRange 9).map iTerm).sum = ∑ k : Fin 9, iTerm k := by rw [Fin.sum_univ_def]
    rw [hsum9]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : ¬ (1 + k.val = 0) := by omega
    have hk1' : 1 + k.val < 10 := by omega
    have hk2 : ¬ (10 + k.val = 0) := by omega
    have hk2a : ¬ (10 + k.val < 10) := by omega
    have hk2b : 10 + k.val < 19 := by omega
    have hk3 : ¬ (19 + k.val = 0) := by omega
    have hk3a : ¬ (19 + k.val < 10) := by omega
    have hk3b : ¬ (19 + k.val < 19) := by omega
    have hidx1 : (⟨1 + k.val - 1, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨10 + k.val - 10, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
    have hidx3 : (⟨19 + k.val - 19, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
    simp only [zqPsiIdx, iTerm, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
      hidx1, hidx2, hidx3]; ring
  rw [hre_eq, him_eq]
  exact hmain

def dyZqSeriesAux (cfRe cfIm cgRe cgIm : Fin 28 → ℤ × ℤ) (rStep : List (ℤ × ℤ))
    (n : ℕ) (psiRatCur : ℤ × ℤ) (rP2 rP1 rC : List (ℤ × ℤ)) : ℕ → List (ℤ × ℤ)
  | 0 =>
      let psiC := dyMul dySqrtPi psiRatCur
      let uf := dyZqCoeffPair cfRe cfIm n psiC rP2 rP1 rC
      let ug := dyZqCoeffPair cgRe cgIm n psiC rP2 rP1 rC
      let qn := dyScaleInt ((n + 1 : ℕ) : ℤ) (dyAdd (dyMul uf.1 ug.1) (dyMul uf.2 ug.2))
      [qn]
  | rem + 1 =>
      let psiC := dyMul dySqrtPi psiRatCur
      let uf := dyZqCoeffPair cfRe cfIm n psiC rP2 rP1 rC
      let ug := dyZqCoeffPair cgRe cgIm n psiC rP2 rP1 rC
      let qn := dyScaleInt ((n + 1 : ℕ) : ℤ) (dyAdd (dyMul uf.1 ug.1) (dyMul uf.2 ug.2))
      let psiRatNxt := dyDivPosInt (2 * ((n + 2 : ℕ) : ℤ)) (dyScaleInt (2 * (n : ℤ) + 1) psiRatCur)
      let rNxt := List.zipWith dyMul rC rStep
      qn :: dyZqSeriesAux cfRe cfIm cgRe cgIm rStep (n + 1) psiRatNxt rP1 rC rNxt rem

def dyZqSeriesCoeffsDy (cfRe cfIm cgRe cgIm : Fin 28 → ℤ × ℤ) (N : ℕ) : List (ℤ × ℤ) :=
  let ones : List (ℤ × ℤ) := List.replicate 9 (dyScale, dyScale)
  dyZqSeriesAux cfRe cfIm cgRe cgIm dyZqRList 0 (dyOfRat (1 / 2)) ones ones ones N

private lemma zipWith_dyMul_getD : ∀ (l1 l2 : List (ℤ × ℤ)) (i : ℕ), i < l1.length → i < l2.length →
    (List.zipWith dyMul l1 l2).getD i (0, 0) = dyMul (l1.getD i (0, 0)) (l2.getD i (0, 0))
  | [], _, _, h1, _ => by simp at h1
  | _, [], _, _, h2 => by simp at h2
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, h1, h2 => by
      simp only [List.length_cons] at h1 h2
      simpa [List.zipWith] using zipWith_dyMul_getD xs ys i (by omega) (by omega)

theorem dyZqSeriesCoeffsDy_sound (cfre cfim cgre cgim : Fin 28 → ℚ)
    (cfRe cfIm cgRe cgIm : Fin 28 → ℤ × ℤ)
    (hcfRe : ∀ i, cfRe i = dyOfRat (cfre i)) (hcfIm : ∀ i, cfIm i = dyOfRat (cfim i))
    (hcgRe : ∀ i, cgRe i = dyOfRat (cgre i)) (hcgIm : ∀ i, cgIm i = dyOfRat (cgim i)) (N : ℕ) :
    ∀ n ≤ N, dyContains ((dyZqSeriesCoeffsDy cfRe cfIm cgRe cgIm N).getD n (0, 0))
      (zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) n) := by
  have hcfRe_dy : ∀ i, dyContains (cfRe i) (cfre i : ℝ) := fun i => by rw [hcfRe i]; exact dyOfRat_sound _
  have hcfIm_dy : ∀ i, dyContains (cfIm i) (cfim i : ℝ) := fun i => by rw [hcfIm i]; exact dyOfRat_sound _
  have hcgRe_dy : ∀ i, dyContains (cgRe i) (cgre i : ℝ) := fun i => by rw [hcgRe i]; exact dyOfRat_sound _
  have hcgIm_dy : ∀ i, dyContains (cgIm i) (cgim i : ℝ) := fun i => by rw [hcgIm i]; exact dyOfRat_sound _
  have hrList_sound : ∀ k : Fin 9, dyContains (dyZqRList.getD k.val (0, 0)) (zqLam k / (1 + zqLam k)) := by
    intro k
    have hget : dyZqRList.getD k.val (0, 0) = dyZqRLit k := by fin_cases k <;> rfl
    rw [hget]; exact dyZqRLit_sound k
  have hrList_len : dyZqRList.length = 9 := rfl
  have haux : ∀ (rem n : ℕ) (psiRatCur : ℤ × ℤ) (rP2 rP1 rC : List (ℤ × ℤ)),
      rC.length = 9 →
      dyContains psiRatCur (psiConstRat n : ℝ) →
      (∀ k : Fin 9, dyContains (rC.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ n)) →
      (1 ≤ n → ∀ k : Fin 9, dyContains (rP1.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ (n - 1))) →
      (2 ≤ n → ∀ k : Fin 9, dyContains (rP2.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ (n - 2))) →
      ∀ i ≤ rem, dyContains
        ((dyZqSeriesAux cfRe cfIm cgRe cgIm dyZqRList n psiRatCur rP2 rP1 rC rem).getD i (0, 0))
        (zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) (n + i)) := by
    intro rem
    induction rem with
    | zero =>
      intro n psiRatCur rP2 rP1 rC _ hpsi hrC hr1 hr2 i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hpsiC : dyContains (dyMul dySqrtPi psiRatCur) (psiConst n) := by
        unfold psiConst; exact dyMul_sound dySqrtPi_sound hpsi
      have ⟨huf1, huf2⟩ := dyZqCoeffPair_sound cfre cfim cfRe cfIm hcfRe_dy hcfIm_dy n hpsiC hrC hr1 hr2
      have ⟨hug1, hug2⟩ := dyZqCoeffPair_sound cgre cgim cgRe cgIm hcgRe_dy hcgIm_dy n hpsiC hrC hr1 hr2
      have hqn := dyScaleInt_sound ((n + 1 : ℕ) : ℤ)
        (dyAdd_sound (dyMul_sound huf1 hug1) (dyMul_sound huf2 hug2))
      have heq : (((n + 1 : ℕ) : ℤ) : ℝ) *
          ((zqCoeff (mkZqC cfre cfim) n).re * (zqCoeff (mkZqC cgre cgim) n).re +
           (zqCoeff (mkZqC cfre cfim) n).im * (zqCoeff (mkZqC cgre cgim) n).im) =
          zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) (n + 0) := by
        unfold zqSeriesCoeff; simp [Complex.mul_re]
      rw [heq] at hqn
      simpa [dyZqSeriesAux] using hqn
    | succ rem ih =>
      intro n psiRatCur rP2 rP1 rC hrClen hpsi hrC hr1 hr2 i hi
      have hpsiC : dyContains (dyMul dySqrtPi psiRatCur) (psiConst n) := by
        unfold psiConst; exact dyMul_sound dySqrtPi_sound hpsi
      cases i with
      | zero =>
        have ⟨huf1, huf2⟩ := dyZqCoeffPair_sound cfre cfim cfRe cfIm hcfRe_dy hcfIm_dy n hpsiC hrC hr1 hr2
        have ⟨hug1, hug2⟩ := dyZqCoeffPair_sound cgre cgim cgRe cgIm hcgRe_dy hcgIm_dy n hpsiC hrC hr1 hr2
        have hqn := dyScaleInt_sound ((n + 1 : ℕ) : ℤ)
          (dyAdd_sound (dyMul_sound huf1 hug1) (dyMul_sound huf2 hug2))
        have heq : (((n + 1 : ℕ) : ℤ) : ℝ) *
            ((zqCoeff (mkZqC cfre cfim) n).re * (zqCoeff (mkZqC cgre cgim) n).re +
             (zqCoeff (mkZqC cfre cfim) n).im * (zqCoeff (mkZqC cgre cgim) n).im) =
            zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) (n + 0) := by
          unfold zqSeriesCoeff; simp [Complex.mul_re]
        rw [heq] at hqn
        simpa [dyZqSeriesAux] using hqn
      | succ j =>
        let psiRatNxt := dyDivPosInt (2 * ((n + 2 : ℕ) : ℤ)) (dyScaleInt (2 * (n : ℤ) + 1) psiRatCur)
        have hpsiNxt : dyContains psiRatNxt (psiConstRat (n + 1) : ℝ) := by
          have h1 := dyDivPosInt_sound (by omega : (0 : ℤ) < 2 * ((n + 2 : ℕ) : ℤ))
            (dyScaleInt_sound (2 * (n : ℤ) + 1) hpsi)
          have heq : (((2 * (n : ℤ) + 1 : ℤ) : ℝ) * (psiConstRat n : ℝ)) / ((2 * ((n + 2 : ℕ) : ℤ) : ℤ) : ℝ) =
              (psiConstRat (n + 1) : ℝ) := by rw [psiConstRat]; push_cast; ring
          rwa [heq] at h1
        have hrNxt_len : (List.zipWith dyMul rC dyZqRList).length = 9 := by
          simp [List.length_zipWith, hrClen, hrList_len]
        have hrNxt : ∀ k : Fin 9, dyContains ((List.zipWith dyMul rC dyZqRList).getD k.val (0, 0))
            ((zqLam k / (1 + zqLam k)) ^ (n + 1)) := by
          intro k
          rw [zipWith_dyMul_getD rC dyZqRList k.val (by omega) (by omega), pow_succ]
          exact dyMul_sound (hrC k) (hrList_sound k)
        have hr1' : 1 ≤ n + 1 → ∀ k : Fin 9, dyContains (rC.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ ((n + 1) - 1)) := by
          intro _ k; simpa using hrC k
        have hr2' : 2 ≤ n + 1 → ∀ k : Fin 9, dyContains (rP1.getD k.val (0, 0)) ((zqLam k / (1 + zqLam k)) ^ ((n + 1) - 2)) := by
          intro h2 k
          have hsub : n + 1 - 2 = n - 1 := by omega
          rw [hsub]; exact hr1 (by omega) k
        have hrec := ih (n + 1) psiRatNxt rP1 rC (List.zipWith dyMul rC dyZqRList) hrNxt_len hpsiNxt hrNxt hr1' hr2' j (by omega)
        have hadd : n + 1 + j = n + (j + 1) := by omega
        rw [hadd] at hrec
        simpa [dyZqSeriesAux, psiRatNxt] using hrec
  intro n hn
  have hones : ∀ k : Fin 9, dyContains ((List.replicate 9 (dyScale, dyScale)).getD k.val (0, 0))
      ((zqLam k / (1 + zqLam k)) ^ 0) := by
    intro k
    have hget : (List.replicate 9 (dyScale, dyScale)).getD k.val (0, 0) = (dyScale, dyScale) := by
      fin_cases k <;> rfl
    rw [hget]; simp [dyContains]
  have h1 := haux N 0 (dyOfRat (1 / 2)) (List.replicate 9 (dyScale, dyScale))
    (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) (by simp)
    (by
      have h := dyOfRat_sound (1 / 2)
      have heq : ((1 / 2 : ℚ) : ℝ) = (psiConstRat 0 : ℝ) := by simp [psiConstRat]
      rwa [heq] at h)
    hones (fun h => by omega) (fun h => by omega) n hn
  simpa [dyZqSeriesCoeffsDy] using h1


theorem realRho_certified_branch (Pq : List (ℕ × ℚ)) (K : ℕ) (R B MP tailQ : ℚ)
    (hR : (1 : ℚ) < R) (hB0 : 0 ≤ B) (hB1 : B < 1) (hMP : 0 ≤ MP)
    (hL1 : (Pq.map fun t => |t.2|).sum ≤ 1)
    (hMP_ok : (Pq.map fun t => |t.2| * R ^ t.1).sum ≤ MP)
    (hre_sphere : ∀ z : ℂ, ‖z‖ = (R : ℝ) → (z * (Polynomial.aeval z (polyOfSparseQ Pq)) ^ 2).re ≤ (B : ℝ))
    (htail_ok : ((piHiQ / 4) * MP) ^ 2 ≤ (1 - B) * (tailQ * R ^ K * (R - 1)) ^ 2)
    (htail_nn : 0 ≤ tailQ) :
    ∃ q : ℕ → ℂ,
      (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
        ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
          (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
          ‖∑ i : Fin m, ∑ j : Fin n,
            A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
      (∀ r ≤ K, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains (dyMul dyPi ((dyRealRhoCoeffs K Pq).getD r (0, 0))) xr) ∧
      Summable (fun r : ℕ => ‖q r‖) ∧
      (∑' r : ℕ, ‖q (K + 1 + r)‖) ≤ (tailQ : ℝ) := by
  let Pr : Polynomial ℝ := polyOfSparseQ Pq
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  have hB0R : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB0
  have hB1R : (B : ℝ) < 1 := by exact_mod_cast hB1
  have hMPR : (0 : ℝ) ≤ (MP : ℝ) := by exact_mod_cast hMP
  have hP_bound : ∀ z : ℂ, ‖z‖ ≤ (R : ℝ) → ‖Polynomial.aeval z Pr‖ ≤ (MP : ℝ) := by
    intro z hz
    have hsum_le : ∀ l : List (ℕ × ℚ),
        ‖Polynomial.aeval z (polyOfSparseQ l)‖ ≤ ((l.map fun t => |t.2| * R ^ t.1).sum : ℚ) := by
      intro l
      induction l with
      | nil => simp [polyOfSparseQ]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        simp only [polyOfSparseQ, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_pow]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        simp only [Complex.coe_algebraMap, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz d) (abs_nonneg _)
    exact (hsum_le Pq).trans (by exact_mod_cast hMP_ok)
  obtain ⟨q, hq_eq, hq_poly, hq_cauchy⟩ :=
    realRho_cauchy_theorem Pr K hR1 hB0R hB1R hMPR hre_sphere hP_bound
  have hL1_Pr : ∑ k ∈ Finset.range (Pr.natDegree + 1), |Pr.coeff k| ≤ 1 := by
    have hcoeff_sum : ∀ l : List (ℕ × ℚ),
        ∑ k ∈ Finset.range (Pr.natDegree + 1), |(polyOfSparseQ l).coeff k| ≤ ((l.map fun t => |t.2|).sum : ℚ) := by
      intro l
      induction l with
      | nil => simp [polyOfSparseQ]
      | cons hd tl ih =>
        rcases hd with ⟨d, c⟩
        have hcons : polyOfSparseQ ((d, c) :: tl) = Polynomial.C (c : ℝ) * Polynomial.X ^ d + polyOfSparseQ tl := by
          simp [polyOfSparseQ]
        rw [hcons]
        simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, Rat.cast_add, Rat.cast_abs]
        have htri : ∑ k ∈ Finset.range (Pr.natDegree + 1),
            |(Polynomial.C (c : ℝ) * Polynomial.X ^ d).coeff k + (polyOfSparseQ tl).coeff k| ≤
            (∑ k ∈ Finset.range (Pr.natDegree + 1), |(Polynomial.C (c : ℝ) * Polynomial.X ^ d).coeff k|) +
            (∑ k ∈ Finset.range (Pr.natDegree + 1), |(polyOfSparseQ tl).coeff k|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun k _ => abs_add_le _ _
        have hsingle : ∑ k ∈ Finset.range (Pr.natDegree + 1), |(Polynomial.C (c : ℝ) * Polynomial.X ^ d).coeff k| ≤ |(c : ℝ)| := by
          have hpt : ∀ k, |(Polynomial.C (c : ℝ) * Polynomial.X ^ d).coeff k| = if k = d then |(c : ℝ)| else 0 := by
            intro k; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
          simp_rw [hpt]
          rw [Finset.sum_ite_eq']
          split_ifs <;> [exact le_rfl; exact abs_nonneg _]
        linarith
    exact (hcoeff_sum Pq).trans (by exact_mod_cast hL1)
  have hC_pos : 0 ≤ (Real.pi / 4) * (MP : ℝ) / Real.sqrt (1 - (B : ℝ)) := by positivity
  have hinvR_lt : (R : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  have hgeom_all : Summable (fun r : ℕ => ((Real.pi / 4) * (MP : ℝ) / Real.sqrt (1 - (B : ℝ))) * ((R : ℝ)⁻¹) ^ r) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr hR0.le) hinvR_lt).summable.mul_left _
  have hq_sum : Summable (fun r : ℕ => ‖q r‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hgeom_all
    have h := hq_cauchy r
    rw [div_eq_mul_inv, ← inv_pow] at h
    exact h
  have htail_le : (∑' r : ℕ, ‖q (K + 1 + r)‖) ≤ (tailQ : ℝ) := by
    let C : ℝ := (Real.pi / 4) * (MP : ℝ) / Real.sqrt (1 - (B : ℝ))
    have hgeom_shift : HasSum (fun r : ℕ => (C / (R : ℝ) ^ (K + 1)) * ((R : ℝ)⁻¹) ^ r)
        ((C / (R : ℝ) ^ (K + 1)) * (1 - (R : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (inv_nonneg.mpr hR0.le) hinvR_lt).mul_left _
    have hsum_shift : Summable (fun r : ℕ => ‖q (K + 1 + r)‖) := by
      have h := (summable_nat_add_iff (K + 1)).mpr hq_sum
      exact h.congr fun r => by rw [Nat.add_comm]
    have hle_pt : ∀ r : ℕ, ‖q (K + 1 + r)‖ ≤ (C / (R : ℝ) ^ (K + 1)) * ((R : ℝ)⁻¹) ^ r := by
      intro r
      have h := hq_cauchy (K + 1 + r)
      have heq : C / (R : ℝ) ^ (K + 1 + r) = (C / (R : ℝ) ^ (K + 1)) * ((R : ℝ)⁻¹) ^ r := by
        rw [pow_add, div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
      rwa [heq] at h
    have htsum := hsum_shift.tsum_le_tsum hle_pt hgeom_shift.summable
    rw [hgeom_shift.tsum_eq] at htsum
    have hclosed : (C / (R : ℝ) ^ (K + 1)) * (1 - (R : ℝ)⁻¹)⁻¹ =
        ((Real.pi / 4) * (MP : ℝ)) / (Real.sqrt (1 - (B : ℝ)) * ((R : ℝ) ^ K * ((R : ℝ) - 1))) := by
      dsimp only [C]
      have hRm1 : (R : ℝ) - 1 ≠ 0 := by linarith
      have hsq : Real.sqrt (1 - (B : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hRp : (R : ℝ) ^ K ≠ 0 := pow_ne_zero K hR0.ne'
      rw [pow_succ]
      field_simp [hR0.ne', hRm1, hsq, hRp]
    rw [hclosed] at htsum
    refine htsum.trans ?_
    have hden_pos : 0 < Real.sqrt (1 - (B : ℝ)) * ((R : ℝ) ^ K * ((R : ℝ) - 1)) := by
      have h1 : 0 < Real.sqrt (1 - (B : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have h2 : 0 < (R : ℝ) - 1 := by linarith
      positivity
    rw [div_le_iff₀ hden_pos]
    have hpi_le : Real.pi ≤ (piHiQ : ℝ) := pi_ivl_contains.2
    have hlhs_le : (Real.pi / 4) * (MP : ℝ) ≤ ((piHiQ : ℝ) / 4) * (MP : ℝ) := by
      have : Real.pi / 4 ≤ (piHiQ : ℝ) / 4 := by linarith
      exact mul_le_mul_of_nonneg_right this hMPR
    have hsq_le : (((piHiQ : ℝ) / 4) * (MP : ℝ)) ^ 2 ≤
        ((tailQ : ℝ) * (Real.sqrt (1 - (B : ℝ)) * ((R : ℝ) ^ K * ((R : ℝ) - 1)))) ^ 2 := by
      have hqR : (((piHiQ : ℝ) / 4) * (MP : ℝ)) ^ 2 ≤
          (1 - (B : ℝ)) * ((tailQ : ℝ) * (R : ℝ) ^ K * ((R : ℝ) - 1)) ^ 2 := by exact_mod_cast htail_ok
      have hsq_eq : ((tailQ : ℝ) * (Real.sqrt (1 - (B : ℝ)) * ((R : ℝ) ^ K * ((R : ℝ) - 1)))) ^ 2 =
          (1 - (B : ℝ)) * ((tailQ : ℝ) * (R : ℝ) ^ K * ((R : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
      linarith
    have hrhs_nn : 0 ≤ (tailQ : ℝ) * (Real.sqrt (1 - (B : ℝ)) * ((R : ℝ) ^ K * ((R : ℝ) - 1))) := by
      have ht : (0 : ℝ) ≤ (tailQ : ℝ) := by exact_mod_cast htail_nn
      positivity
    nlinarith [hlhs_le, hsq_le, hrhs_nn]
  refine ⟨q, ?_, ?_, hq_sum, htail_le⟩
  · intro m n d A M hA u v hu hv
    let ρ : Fin (Pr.natDegree + 1) → ℝ := fun k => Pr.coeff k.val
    have hρ : ∑ k : Fin (Pr.natDegree + 1), |ρ k| ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => |Pr.coeff k|)]
      exact hL1_Pr
    have hq_eq' : ∀ w : ℂ, ‖w‖ ≤ 1 →
        let wρ := ∑ k : Fin (Pr.natDegree + 1), (ρ k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k.val)))
        ∑' j : ℕ, (haagerupAlpha j : ℂ) * (wρ * ((‖wρ‖ : ℂ) ^ (2 * j))) =
          ∑' r : ℕ, q r * (w * ((‖w‖ : ℂ) ^ (2 * r))) := by
      intro w hw
      have hwρ : (∑ k : Fin (Pr.natDegree + 1), (ρ k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k.val)))) =
          ∑ k ∈ Finset.range (Pr.natDegree + 1), (Pr.coeff k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k))) :=
        Fin.sum_univ_eq_sum_range (fun k => (Pr.coeff k : ℂ) * (w * ((‖w‖ : ℂ) ^ (2 * k)))) _
      dsimp only
      rw [hwρ]
      exact hq_eq w hw
    exact realRho_branch_bound A M hA ρ hρ q hq_eq' u v hu hv
  · intro r hr
    refine ⟨(realRhoPoly Pr K).coeff r, hq_poly r hr, ?_⟩
    have h1 := dyMul_sound dyPi_sound (dyRealRhoCoeffs_sound K Pq r hr)
    have heq : Real.pi * (((realRhoPoly Pr K).coeff r) / Real.pi) = (realRhoPoly Pr K).coeff r :=
      mul_div_cancel₀ _ Real.pi_pos.ne'
    rwa [heq] at h1


theorem zeroQuad_certified_branch (cfre cfim cgre cgim cfN cgN : Fin 28 → ℚ)
    (cfRe cfIm cgRe cgIm : Fin 28 → ℤ × ℤ)
    (hcfRe : ∀ i, cfRe i = dyOfRat (cfre i)) (hcfIm : ∀ i, cfIm i = dyOfRat (cfim i))
    (hcgRe : ∀ i, cgRe i = dyOfRat (cgre i)) (hcgIm : ∀ i, cgIm i = dyOfRat (cgim i))
    (tSplitF tSplitG : ℚ) (htSF : 0 ≤ tSplitF) (htSG : 0 ≤ tSplitG)
    (gridf1 gridf2 gridg1 gridg2 : List ℚ)
    (hgridf1 : checkDyZqChordGridRange cfRe cfIm 0 tSplitF gridf1 = true)
    (hgridf2 : checkDyZqChordGridRange cfRe cfIm tSplitF 24 gridf2 = true)
    (htailf : checkDyZqTail24 cfre cfim cfN = true)
    (hgridg1 : checkDyZqChordGridRange cgRe cgIm 0 tSplitG gridg1 = true)
    (hgridg2 : checkDyZqChordGridRange cgRe cgIm tSplitG 24 gridg2 = true)
    (htailg : checkDyZqTail24 cgre cgim cgN = true)
    (horth : cfre 0 * cgre 0 + cfim 0 * cgim 0 = 0) :
    let q : ℕ → ℂ := fun r => (zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) r : ℂ)
    (∀ {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
      ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
        (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
        ‖∑ i : Fin m, ∑ j : Fin n,
          A i j * (∑' r : ℕ, q r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M) ∧
    (∀ r ≤ 360, ∃ xr : ℝ, q r = (xr : ℂ) ∧ dyContains ((dyZqSeriesCoeffsDy cfRe cfIm cgRe cgIm 360).getD r (0, 0)) xr) ∧
    Summable (fun r : ℕ => ‖q r‖) ∧
    (∑' r : ℕ, ‖q (360 + 1 + r)‖) ≤ (dyZqTailBound361Q cfN cgN : ℝ) := by
  have hcf_disk := checkDyZqDisk_sound cfre cfim cfN cfRe cfIm hcfRe hcfIm tSplitF htSF gridf1 gridf2 hgridf1 hgridf2 htailf
  have hcg_disk := checkDyZqDisk_sound cgre cgim cgN cgRe cgIm hcgRe hcgIm tSplitG htSG gridg1 gridg2 hgridg1 hgridg2 htailg
  have hcfN := (checkDyZqTail24_sound cfre cfim cfN htailf).1
  have hcgN := (checkDyZqTail24_sound cgre cgim cgN htailg).1
  have horthC : (mkZqC cfre cfim 0 * star (mkZqC cgre cgim 0)).re = 0 := by
    simp only [mkZqC, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    have hq : (cfre 0 : ℝ) * (cgre 0 : ℝ) + (cfim 0 : ℝ) * (cgim 0 : ℝ) = 0 := by exact_mod_cast horth
    linarith
  obtain ⟨hsum_tail, htail_le⟩ := zeroQuad_tail_361 (mkZqC cfre cfim) (mkZqC cgre cgim) cfN cgN hcfN hcgN horthC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n d A M hA u v hu hv
    exact zeroQuad_branch_bound A M hA (mkZqC cfre cfim) (mkZqC cgre cgim) hcf_disk hcg_disk u v hu hv
  · intro r hr
    exact ⟨zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) r, rfl,
      dyZqSeriesCoeffsDy_sound cfre cfim cgre cgim cfRe cfIm cgRe cgIm hcfRe hcfIm hcgRe hcgIm 360 r hr⟩
  · rw [← summable_nat_add_iff 361]
    exact hsum_tail.congr fun m => by
      rw [Complex.norm_real, Real.norm_eq_abs, Nat.add_comm]
  · have hcongr : (fun r : ℕ => ‖((zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) (360 + 1 + r) : ℝ) : ℂ)‖) =
        fun r : ℕ => |zqSeriesCoeff (mkZqC cfre cfim) (mkZqC cgre cgim) (361 + r)| := by
      ext r; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hcongr]
    exact htail_le

theorem master_mixture_bound {B : ℕ} (Nmax : ℕ)
    (w : Fin B → ℚ) (hw0 : ∀ b, 0 ≤ w b) (hw1 : (∑ b : Fin B, w b) ≤ 1)
    (K : Fin B → ℕ) (hK : ∀ b, K b ≤ Nmax)
    (q : Fin B → ℕ → ℂ)
    (tbl : Fin B → List (ℤ × ℤ))
    (tail : Fin B → ℚ) (_htail0 : ∀ b, 0 ≤ tail b)
    (hq_head : ∀ b r, r ≤ K b → ∃ xr : ℝ, q b r = (xr : ℂ) ∧ dyContains ((tbl b).getD r (0, 0)) xr)
    (hq_sum : ∀ b, Summable (fun r : ℕ => ‖q b r‖))
    (hq_tail : ∀ b, (∑' r : ℕ, ‖q b (K b + 1 + r)‖) ≤ (tail b : ℝ))
    (hq_ker : ∀ b {m n d : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ), BilinearBound m n A M →
      ∀ (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
        (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
        ‖∑ i : Fin m, ∑ j : Fin n,
          A i j * (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ M)
    (targetNum targetDen : ℚ) (_hNum : 0 < targetNum) (hDen : 0 < targetDen)
    (hMaster :
      let qMixIvl : ℕ → ℤ × ℤ := fun r =>
        ∑ b : Fin B, if r ≤ K b then dyMul (dyOfRat (w b)) ((tbl b).getD r (0, 0)) else (0, 0)
      let headAbsHi : ℤ := ∑ r ∈ Finset.Icc 1 Nmax, dyAbsHi (qMixIvl r)
      let tailHi : ℤ := ∑ b : Fin B, (dyOfRat (w b * tail b)).2
      let denomLo : ℤ := (qMixIvl 0).1 - headAbsHi - tailHi
      (0 : ℤ) < denomLo ∧ (targetDen : ℚ) * (dyScale : ℚ) ≤ (targetNum : ℚ) * (denomLo : ℚ))
    {m n : ℕ} (A : Fin m → Fin n → ℂ) (M : ℝ) (hA : BilinearBound m n A M) :
    hilbertSup m n A ≤ ((targetNum : ℝ) / (targetDen : ℝ)) * M := by
  let qMix : ℕ → ℂ := fun r => ∑ b : Fin B, ((w b : ℝ) : ℂ) * q b r
  have hM0 : 0 ≤ M := by
    have h0 := hA (fun _ => 0) (fun _ => 0) (fun _ => by simp) (fun _ => by simp)
    simpa using h0
  have hqMix_sum : Summable (fun r : ℕ => ‖qMix r‖) := by
    have hmaj : Summable (fun r : ℕ => ∑ b : Fin B, (w b : ℝ) * ‖q b r‖) :=
      summable_sum fun b _ => (hq_sum b).mul_left (w b : ℝ)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hmaj
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Rat.cast_nonneg.mpr (hw0 b))]
  have h0_exists : ∀ b : Fin B, ∃ x0 : ℝ, q b 0 = (x0 : ℂ) ∧ dyContains ((tbl b).getD 0 (0, 0)) x0 :=
    fun b => hq_head b 0 (Nat.zero_le _)
  choose x0 hx0_eq hx0_dy using h0_exists
  let q0 : ℝ := ∑ b : Fin B, (w b : ℝ) * x0 b
  have hqMix0 : qMix 0 = (q0 : ℂ) := by
    simp only [qMix, q0, hx0_eq, Complex.ofReal_sum, Complex.ofReal_mul]
  let qHead : ℕ → ℂ := fun r => ∑ b : Fin B, if r ≤ K b then ((w b : ℝ) : ℂ) * q b r else 0
  let qTail : ℕ → ℂ := fun r => ∑ b : Fin B, if r ≤ K b then 0 else ((w b : ℝ) : ℂ) * q b r
  have hsplit_r : ∀ r : ℕ, qMix r = qHead r + qTail r := by
    intro r
    simp only [qMix, qHead, qTail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hqHead_dy : ∀ r : ℕ, ∃ hr : ℝ, qHead r = (hr : ℂ) ∧
      dyContains (∑ b : Fin B, if r ≤ K b then dyMul (dyOfRat (w b)) ((tbl b).getD r (0, 0)) else (0, 0)) hr := by
    intro r
    have hterm : ∀ b : Fin B, ∃ xb : ℝ,
        (if r ≤ K b then ((w b : ℝ) : ℂ) * q b r else 0) = (xb : ℂ) ∧
        dyContains (if r ≤ K b then dyMul (dyOfRat (w b)) ((tbl b).getD r (0, 0)) else (0, 0)) xb := by
      intro b
      by_cases hle : r ≤ K b
      · obtain ⟨xr, hxr_eq, hxr_dy⟩ := hq_head b r hle
        refine ⟨(w b : ℝ) * xr, by simp [hle, hxr_eq], ?_⟩
        simpa [hle] using dyMul_sound (dyOfRat_sound (w b)) hxr_dy
      · exact ⟨0, by simp [hle], by simpa [hle] using dyContains_zero⟩
    choose xb hxb_eq hxb_dy using hterm
    refine ⟨∑ b : Fin B, xb b, ?_, ?_⟩
    · simp only [qHead, hxb_eq, Complex.ofReal_sum]
    ·
      have hsum_dy : ∀ (s : Finset (Fin B)) (f : Fin B → ℤ × ℤ) (g : Fin B → ℝ),
          (∀ b ∈ s, dyContains (f b) (g b)) →
          dyContains (∑ b ∈ s, f b) (∑ b ∈ s, g b) := by
        intro s f g hfg
        classical
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          change dyContains (0, 0) 0
          exact dyContains_zero
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change dyContains (dyAdd (f a) (∑ b ∈ s, f b)) _
          exact dyAdd_sound (hfg a (Finset.mem_insert_self a s))
            (ih fun b hb => hfg b (Finset.mem_insert_of_mem hb))
      exact hsum_dy Finset.univ _ _ fun b _ => hxb_dy b
  let qMixIvl : ℕ → ℤ × ℤ := fun r =>
    ∑ b : Fin B, if r ≤ K b then dyMul (dyOfRat (w b)) ((tbl b).getD r (0, 0)) else (0, 0)
  have hq0_dy : dyContains (qMixIvl 0) q0 := by
    obtain ⟨hr, hreq, hrdy⟩ := hqHead_dy 0
    have hq0_eq : q0 = hr := by
      have h1 : (q0 : ℂ) = qHead 0 := by
        rw [← hqMix0]; simp [qMix, qHead]
      rw [hreq] at h1
      exact Complex.ofReal_injective h1
    rwa [hq0_eq]
  have hsum_shift : Summable (fun r : ℕ => ‖qMix (r + 1)‖) := (summable_nat_add_iff 1).mpr hqMix_sum
  have htail_bound_all : (∑' r : ℕ, ‖qMix (r + 1)‖) ≤
      ((∑ r ∈ Finset.Icc 1 Nmax, dyAbsHi (qMixIvl r) : ℤ) : ℝ) / (dyScale : ℝ) +
      ((∑ b : Fin B, (dyOfRat (w b * tail b)).2 : ℤ) : ℝ) / (dyScale : ℝ) := by
    have hqHead_zero : ∀ r : ℕ, Nmax < r → qHead r = 0 := by
      intro r hr
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬ (r ≤ K b) := by have := hK b; omega
      simp [hnot]
    have hqHead_sum : Summable (fun r : ℕ => ‖qHead (r + 1)‖) := by
      refine summable_of_ne_finset_zero (s := Finset.range Nmax) fun r hr => ?_
      rw [Finset.mem_range, not_lt] at hr
      rw [hqHead_zero (r + 1) (by omega), norm_zero]
    have hqTail_sum : Summable (fun r : ℕ => ‖qTail (r + 1)‖) := by
      have hmaj : Summable (fun r : ℕ => ∑ b : Fin B, (w b : ℝ) * ‖q b (r + 1)‖) :=
        summable_sum fun b _ => ((summable_nat_add_iff 1).mpr (hq_sum b)).mul_left (w b : ℝ)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hmaj
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      split_ifs
      · rw [norm_zero]; exact mul_nonneg (Rat.cast_nonneg.mpr (hw0 b)) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Rat.cast_nonneg.mpr (hw0 b))]
    have htri : (∑' r : ℕ, ‖qMix (r + 1)‖) ≤ (∑' r : ℕ, ‖qHead (r + 1)‖) + (∑' r : ℕ, ‖qTail (r + 1)‖) := by
      rw [← hqHead_sum.tsum_add hqTail_sum]
      refine hsum_shift.tsum_le_tsum (fun r => ?_) (hqHead_sum.add hqTail_sum)
      rw [hsplit_r (r + 1)]
      exact norm_add_le _ _
    have hHead_le : (∑' r : ℕ, ‖qHead (r + 1)‖) ≤
        ((∑ r ∈ Finset.Icc 1 Nmax, dyAbsHi (qMixIvl r) : ℤ) : ℝ) / (dyScale : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range Nmax) fun r hr => by
        rw [Finset.mem_range, not_lt] at hr; rw [hqHead_zero (r + 1) (by omega), norm_zero]]
      have hbij : ∑ r ∈ Finset.range Nmax, ‖qHead (r + 1)‖ = ∑ r ∈ Finset.Icc 1 Nmax, ‖qHead r‖ := by
        refine Finset.sum_bij (fun r _ => r + 1) (fun r hr => by simp at hr ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun r hr => ⟨r - 1, by simp at hr ⊢; omega, by simp at hr; omega⟩)
          (fun _ _ => rfl)
      rw [hbij, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun r _ => ?_
      obtain ⟨hr, hreq, hrdy⟩ := hqHead_dy r
      rw [hreq, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ dyScale_posR]
      exact dyAbsHi_sound hrdy
    have hTail_le : (∑' r : ℕ, ‖qTail (r + 1)‖) ≤
        ((∑ b : Fin B, (dyOfRat (w b * tail b)).2 : ℤ) : ℝ) / (dyScale : ℝ) := by
      have hterm_b : ∀ b : Fin B,
          Summable (fun r : ℕ => if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖) ∧
          (∑' r : ℕ, if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖) ≤
            (w b : ℝ) * (tail b : ℝ) := by
        intro b
        have hmaj : Summable (fun r : ℕ => (w b : ℝ) * ‖q b (r + 1)‖) :=
          ((summable_nat_add_iff 1).mpr (hq_sum b)).mul_left _
        have hsb : Summable (fun r : ℕ => if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖) :=
          Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Rat.cast_nonneg.mpr (hw0 b)) (norm_nonneg _)])
            (fun r => by split_ifs <;> [exact mul_nonneg (Rat.cast_nonneg.mpr (hw0 b)) (norm_nonneg _); exact le_rfl]) hmaj
        refine ⟨hsb, ?_⟩
        rw [← hsb.sum_add_tsum_nat_add (K b)]
        have hzero : ∑ r ∈ Finset.range (K b), (if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [Finset.mem_range] at hr
          simp [show r + 1 ≤ K b by omega]
        rw [hzero, zero_add]
        have hcongr : (fun r : ℕ => if r + K b + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + K b + 1)‖) =
            fun r : ℕ => (w b : ℝ) * ‖q b (K b + 1 + r)‖ := by
          ext r
          have hadd : r + K b + 1 = K b + 1 + r := by omega
          have hnot : ¬ (K b + 1 + r ≤ K b) := by omega
          rw [hadd, ite_eq_right_iff]; intro h; exact absurd h hnot
        rw [hcongr, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hq_tail b) (Rat.cast_nonneg.mpr (hw0 b))
      have hpt : ∀ r : ℕ, ‖qTail (r + 1)‖ ≤
          ∑ b : Fin B, if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖ := by
        intro r
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        split_ifs
        · simp
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Rat.cast_nonneg.mpr (hw0 b))]
      have hsum_rhs : Summable (fun r : ℕ => ∑ b : Fin B, if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖) :=
        summable_sum fun b _ => (hterm_b b).1
      calc (∑' r : ℕ, ‖qTail (r + 1)‖)
          ≤ ∑' r : ℕ, ∑ b : Fin B, if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖ :=
              hqTail_sum.tsum_le_tsum hpt hsum_rhs
        _ = ∑ b : Fin B, ∑' r : ℕ, if r + 1 ≤ K b then (0 : ℝ) else (w b : ℝ) * ‖q b (r + 1)‖ :=
              Summable.tsum_finsetSum fun b _ => (hterm_b b).1
        _ ≤ ∑ b : Fin B, (w b : ℝ) * (tail b : ℝ) := Finset.sum_le_sum fun b _ => (hterm_b b).2
        _ ≤ ((∑ b : Fin B, (dyOfRat (w b * tail b)).2 : ℤ) : ℝ) / (dyScale : ℝ) := by
            rw [Int.cast_sum, Finset.sum_div]
            refine Finset.sum_le_sum fun b _ => ?_
            rw [le_div_iff₀ dyScale_posR]
            have h := (dyOfRat_sound (w b * tail b)).2
            simpa [Rat.cast_mul] using h
    linarith
  dsimp only at hMaster
  rcases hMaster with ⟨hdenomLo_pos, hratio_Q⟩
  let headAbsHi : ℤ := ∑ r ∈ Finset.Icc 1 Nmax, dyAbsHi (qMixIvl r)
  let tailHi : ℤ := ∑ b : Fin B, (dyOfRat (w b * tail b)).2
  let denomLo : ℤ := (qMixIvl 0).1 - headAbsHi - tailHi
  have hdenom_ge : (denomLo : ℝ) / (dyScale : ℝ) ≤ q0 - ∑' r : ℕ, ‖qMix (r + 1)‖ := by
    have hq0_lo : ((qMixIvl 0).1 : ℝ) / (dyScale : ℝ) ≤ q0 := by
      rw [div_le_iff₀ dyScale_posR]; exact hq0_dy.1
    have hd_eq : (denomLo : ℝ) / (dyScale : ℝ) =
        ((qMixIvl 0).1 : ℝ) / (dyScale : ℝ) - (headAbsHi : ℝ) / (dyScale : ℝ) - (tailHi : ℝ) / (dyScale : ℝ) := by
      dsimp only [denomLo]; push_cast; ring
    linarith
  have hdenomLo_posR : (0 : ℝ) < (denomLo : ℝ) / (dyScale : ℝ) :=
    div_pos (by exact_mod_cast hdenomLo_pos) dyScale_posR
  have hdenom_pos : 0 < q0 - ∑' r : ℕ, ‖qMix (r + 1)‖ := hdenomLo_posR.trans_le hdenom_ge
  have hker_mix : ∀ (d : ℕ) (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
      (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ‖∑ i : Fin m, ∑ j : Fin n, A i j *
        (∑' r : ℕ, qMix r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖ ≤ 1 * M := by
    intro d u v hu hv
    have hswap : (∑ i : Fin m, ∑ j : Fin n, A i j *
        (∑' r : ℕ, qMix r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))) =
        ∑ b : Fin B, ((w b : ℝ) : ℂ) *
          (∑ i : Fin m, ∑ j : Fin n, A i j *
            (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))) := by
      have hinner : ∀ i j,
          (∑' r : ℕ, qMix r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) =
          ∑ b : Fin B, ((w b : ℝ) : ℂ) *
            (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) := by
        intro i j
        have hw : ‖inner ℂ (u i) (v j)‖ ≤ 1 := by
          calc ‖inner ℂ (u i) (v j)‖ ≤ ‖u i‖ * ‖v j‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hu i, hv j, mul_one]
        have hsb : ∀ b : Fin B, Summable (fun r : ℕ =>
            ((w b : ℝ) : ℂ) * q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) := by
          intro b
          refine Summable.of_norm_bounded ((hq_sum b).mul_left (w b : ℝ)) fun r => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Rat.cast_nonneg.mpr (hw0 b)),
            norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          have hw1 : ‖inner ℂ (u i) (v j)‖ * ‖inner ℂ (u i) (v j)‖ ^ (2 * r) ≤ 1 := by
            have := pow_le_one₀ (norm_nonneg (inner ℂ (u i) (v j))) hw (n := 2 * r)
            nlinarith [norm_nonneg (inner ℂ (u i) (v j))]
          exact mul_le_of_le_one_right (mul_nonneg (Rat.cast_nonneg.mpr (hw0 b)) (norm_nonneg _)) hw1
        have hpt : (fun r : ℕ => qMix r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) =
            fun r : ℕ => ∑ b : Fin B, ((w b : ℝ) : ℂ) * q b r *
              (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))) := by
          ext r; simp only [qMix, Finset.sum_mul]
        rw [hpt, Summable.tsum_finsetSum fun b _ => hsb b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun r => by ring
      simp_rw [hinner]
      have h1 : ∀ i : Fin m, ∑ j : Fin n, A i j *
          ∑ b : Fin B, ((w b : ℝ) : ℂ) *
            (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) =
          ∑ b : Fin B, ((w b : ℝ) : ℂ) * ∑ j : Fin n, A i j *
            (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r)))) := by
        intro i
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b : Fin B, ‖((w b : ℝ) : ℂ) * ∑ i : Fin m, ∑ j : Fin n, A i j *
            (∑' r : ℕ, q b r * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * r))))‖
        ≤ ∑ b : Fin B, (w b : ℝ) * M := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Rat.cast_nonneg.mpr (hw0 b))]
          exact mul_le_mul_of_nonneg_left (hq_ker b A M hA u v hu hv) (Rat.cast_nonneg.mpr (hw0 b))
      _ = (∑ b : Fin B, (w b : ℝ)) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hw1) hM0
  have hdual := haagerup_duality_bound A M 1 q0 qMix hqMix0 hqMix_sum hdenom_pos hker_mix
  refine hdual.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hM0
  have hinv_le : 1 / (q0 - ∑' r : ℕ, ‖qMix (r + 1)‖) ≤ (dyScale : ℝ) / (denomLo : ℝ) := by
    rw [one_div, div_eq_mul_inv]
    have h1 := inv_anti₀ hdenomLo_posR hdenom_ge
    rw [inv_div] at h1
    simpa [div_eq_mul_inv] using h1
  have hratioR : (dyScale : ℝ) / (denomLo : ℝ) ≤ (targetNum : ℝ) / (targetDen : ℝ) := by
    have hdenPos : (0 : ℝ) < (targetDen : ℝ) := by exact_mod_cast hDen
    have hdPos : (0 : ℝ) < (denomLo : ℝ) := by exact_mod_cast hdenomLo_pos
    rw [div_le_div_iff₀ hdPos hdenPos]
    have hqR : (targetDen : ℝ) * (dyScale : ℝ) ≤ (targetNum : ℝ) * (denomLo : ℝ) := by exact_mod_cast hratio_Q
    linarith
  exact hinv_le.trans hratioR

end ComplexGrothendieckUB
