module

public import ComplexGrothendieckUB.DyadicSeriesCert


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology Polynomial


def dyCosC2 : ℤ × ℤ := dyOfRat (-1 / 2)
def dyCosC4 : ℤ × ℤ := dyOfRat (1 / 24)
def dyCosC6 : ℤ × ℤ := dyOfRat (-1 / 720)
def dyCosC8 : ℤ × ℤ := dyOfRat (1 / 40320)
def dyCosC10 : ℤ × ℤ := dyOfRat (-1 / 3628800)
def dyCosC12 : ℤ × ℤ := dyOfRat (1 / 479001600)
def dyCosC14 : ℤ × ℤ := dyOfRat (-1 / 87178291200)
def dyCosC16 : ℤ × ℤ := dyOfRat (1 / 20922789888000)

def dyCosIvlAt (k : ℕ) (a b : ℚ) (q : ℤ) : ℤ × ℤ :=
  let m : ℚ := (a + b) / 2
  let h : ℚ := (b - a) / 2
  let r := dySub (dyOfRat ((k : ℚ) * m)) (dyScaleInt (2 * q) dyPi)
  let s1 := dySq r
  let s2 := dySqNonneg s1
  let s3 := dyMul s1 s2
  let s4 := dySqNonneg s2
  let s5 := dyMul s1 s4
  let s6 := dyMul s2 s4
  let s7 := dyMul s3 s4
  let s8 := dySqNonneg s4
  let base :=
    dyAdd (dyScale, dyScale)
    (dyAdd (dyMul dyCosC2 s1)
    (dyAdd (dyMul dyCosC4 s2)
    (dyAdd (dyMul dyCosC6 s3)
    (dyAdd (dyMul dyCosC8 s4)
    (dyAdd (dyMul dyCosC10 s5)
    (dyAdd (dyMul dyCosC12 s6)
      (dyMul dyCosC14 s7)))))))
  let err16 := dyMul dyCosC16 s8
  let lip := (dyOfRat ((k : ℚ) * h)).2
  let lo := max (-dyScale) (base.1 - lip)
  let hi := min dyScale (base.2 + err16.2 + lip)
  (lo, hi)

theorem dyCosIvlAt_sound (k : ℕ) {a b : ℚ} (q : ℤ) {θ : ℝ}
    (hθ : (a : ℝ) ≤ θ ∧ θ ≤ (b : ℝ)) :
    dyContains (dyCosIvlAt k a b q) (Real.cos ((k : ℝ) * θ)) := by
  let m : ℚ := (a + b) / 2
  let h : ℚ := (b - a) / 2
  let r : ℝ := (k : ℝ) * (m : ℝ) - (2 * (q : ℝ)) * Real.pi
  have hcos_shift : Real.cos ((k : ℝ) * (m : ℝ)) = Real.cos r := by
    have hr : (k : ℝ) * (m : ℝ) = r + (q : ℤ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [hr, Real.cos_add_int_mul_two_pi]
  let rDy := dySub (dyOfRat ((k : ℚ) * m)) (dyScaleInt (2 * q) dyPi)
  let s1 := dySq rDy
  let s2 := dySqNonneg s1
  let s3 := dyMul s1 s2
  let s4 := dySqNonneg s2
  let s5 := dyMul s1 s4
  let s6 := dyMul s2 s4
  let s7 := dyMul s3 s4
  let s8 := dySqNonneg s4
  let base :=
    dyAdd (dyScale, dyScale)
    (dyAdd (dyMul dyCosC2 s1)
    (dyAdd (dyMul dyCosC4 s2)
    (dyAdd (dyMul dyCosC6 s3)
    (dyAdd (dyMul dyCosC8 s4)
    (dyAdd (dyMul dyCosC10 s5)
    (dyAdd (dyMul dyCosC12 s6)
      (dyMul dyCosC14 s7)))))))
  let err16 := dyMul dyCosC16 s8
  have hr_dy : dyContains rDy r := by
    have h1 := dySub_sound (dyOfRat_sound ((k : ℚ) * m)) (dyScaleInt_sound (2 * q) dyPi_sound)
    simpa [r, rDy] using h1
  have hs1 : dyContains s1 (r ^ 2) := dySq_sound hr_dy
  have hs2 : dyContains s2 ((r ^ 2) ^ 2) := dySqNonneg_sound (sq_nonneg r) hs1
  have hs3 : dyContains s3 (r ^ 2 * (r ^ 2) ^ 2) := dyMul_sound hs1 hs2
  have hs4 : dyContains s4 (((r ^ 2) ^ 2) ^ 2) := dySqNonneg_sound (by positivity : 0 ≤ (r ^ 2) ^ 2) hs2
  have hs5 : dyContains s5 (r ^ 2 * ((r ^ 2) ^ 2) ^ 2) := dyMul_sound hs1 hs4
  have hs6 : dyContains s6 ((r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2) := dyMul_sound hs2 hs4
  have hs7 : dyContains s7 (r ^ 2 * (r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2) := dyMul_sound hs3 hs4
  have hs8 : dyContains s8 ((((r ^ 2) ^ 2) ^ 2) ^ 2) := dySqNonneg_sound (by positivity : 0 ≤ ((r ^ 2) ^ 2) ^ 2) hs4
  have hbase : dyContains base
      ((1 : ℝ) + (((-1 / 2 : ℚ) : ℝ) * r ^ 2 + (((1 / 24 : ℚ) : ℝ) * (r ^ 2) ^ 2 +
      (((-1 / 720 : ℚ) : ℝ) * (r ^ 2 * (r ^ 2) ^ 2) + (((1 / 40320 : ℚ) : ℝ) * ((r ^ 2) ^ 2) ^ 2 +
      (((-1 / 3628800 : ℚ) : ℝ) * (r ^ 2 * ((r ^ 2) ^ 2) ^ 2) +
      (((1 / 479001600 : ℚ) : ℝ) * ((r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2) +
      ((-1 / 87178291200 : ℚ) : ℝ) * (r ^ 2 * (r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2)))))))) :=
    dyAdd_sound (by simp [dyContains] : dyContains (dyScale, dyScale) (1 : ℝ))
    (dyAdd_sound (dyMul_sound (dyOfRat_sound (-1 / 2)) hs1)
    (dyAdd_sound (dyMul_sound (dyOfRat_sound (1 / 24)) hs2)
    (dyAdd_sound (dyMul_sound (dyOfRat_sound (-1 / 720)) hs3)
    (dyAdd_sound (dyMul_sound (dyOfRat_sound (1 / 40320)) hs4)
    (dyAdd_sound (dyMul_sound (dyOfRat_sound (-1 / 3628800)) hs5)
    (dyAdd_sound (dyMul_sound (dyOfRat_sound (1 / 479001600)) hs6)
      (dyMul_sound (dyOfRat_sound (-1 / 87178291200)) hs7)))))))
  have hbase_val :
      (1 : ℝ) + (((-1 / 2 : ℚ) : ℝ) * r ^ 2 + (((1 / 24 : ℚ) : ℝ) * (r ^ 2) ^ 2 +
      (((-1 / 720 : ℚ) : ℝ) * (r ^ 2 * (r ^ 2) ^ 2) + (((1 / 40320 : ℚ) : ℝ) * ((r ^ 2) ^ 2) ^ 2 +
      (((-1 / 3628800 : ℚ) : ℝ) * (r ^ 2 * ((r ^ 2) ^ 2) ^ 2) +
      (((1 / 479001600 : ℚ) : ℝ) * ((r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2) +
      ((-1 / 87178291200 : ℚ) : ℝ) * (r ^ 2 * (r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2))))))) =
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
      r ^ 12 / 479001600 - r ^ 14 / 87178291200 := by
    push_cast; ring
  have herr16 : dyContains err16 (((1 / 20922789888000 : ℚ) : ℝ) * ((((r ^ 2) ^ 2) ^ 2) ^ 2)) :=
    dyMul_sound (dyOfRat_sound (1 / 20922789888000)) hs8
  have herr16_val : ((1 / 20922789888000 : ℚ) : ℝ) * ((((r ^ 2) ^ 2) ^ 2) ^ 2) =
      r ^ 16 / 20922789888000 := by push_cast; ring
  have hlipR : |Real.cos ((k : ℝ) * θ) - Real.cos r| ≤ (k : ℝ) * (h : ℝ) := by
    rw [← hcos_shift]
    have h1 := Real.abs_cos_sub_cos_le ((k : ℝ) * θ) ((k : ℝ) * (m : ℝ))
    have h2 : |(k : ℝ) * θ - (k : ℝ) * (m : ℝ)| = (k : ℝ) * |θ - (m : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have h3 : |θ - (m : ℝ)| ≤ (h : ℝ) := by
      rw [abs_le]; dsimp only [m, h]; push_cast; constructor <;> linarith
    calc |Real.cos ((k : ℝ) * θ) - Real.cos ((k : ℝ) * (m : ℝ))|
        ≤ |(k : ℝ) * θ - (k : ℝ) * (m : ℝ)| := h1
      _ = (k : ℝ) * |θ - (m : ℝ)| := h2
      _ ≤ (k : ℝ) * (h : ℝ) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  have hlip_dy : ((k : ℝ) * (h : ℝ)) * (dyScale : ℝ) ≤ ((dyOfRat ((k : ℚ) * h)).2 : ℝ) := by
    simpa [dyContains] using (dyOfRat_sound ((k : ℚ) * h)).2
  have hS := dyScale_posR
  have hcr_lo := cos_ge_taylor14 r
  have hcr_hi := cos_le_taylor16 r
  rw [abs_le] at hlipR
  have hbase1 : (base.1 : ℝ) ≤
      (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
        r ^ 12 / 479001600 - r ^ 14 / 87178291200) * (dyScale : ℝ) := by
    rw [← hbase_val]; exact hbase.1
  have hbase2 : (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
        r ^ 12 / 479001600 - r ^ 14 / 87178291200) * (dyScale : ℝ) ≤
      (base.2 : ℝ) := by
    rw [← hbase_val]; exact hbase.2
  have herr2 : (r ^ 16 / 20922789888000) * (dyScale : ℝ) ≤ (err16.2 : ℝ) := by
    rw [← herr16_val]; exact herr16.2
  have hcos_lo_S : (-dyScale : ℝ) ≤ Real.cos ((k : ℝ) * θ) * (dyScale : ℝ) := by
    have := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos ((k : ℝ) * θ)) hS.le; linarith
  have hcos_hi_S : Real.cos ((k : ℝ) * θ) * (dyScale : ℝ) ≤ (dyScale : ℝ) := by
    have := mul_le_mul_of_nonneg_right (Real.cos_le_one ((k : ℝ) * θ)) hS.le; linarith
  have hdiff_lo : -(Real.cos ((k : ℝ) * θ) - Real.cos r) * (dyScale : ℝ) ≤ ((dyOfRat ((k : ℚ) * h)).2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right (show -(Real.cos ((k : ℝ) * θ) - Real.cos r) ≤ (k : ℝ) * (h : ℝ) by linarith) hS.le
    linarith
  have hdiff_hi : (Real.cos ((k : ℝ) * θ) - Real.cos r) * (dyScale : ℝ) ≤ ((dyOfRat ((k : ℚ) * h)).2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hlipR.2 hS.le
    linarith
  have hcr_loS := mul_le_mul_of_nonneg_right hcr_lo hS.le
  have hcr_hiS := mul_le_mul_of_nonneg_right hcr_hi hS.le
  have hdef : dyCosIvlAt k a b q =
      (max (-dyScale) (base.1 - (dyOfRat ((k : ℚ) * h)).2),
       min dyScale (base.2 + err16.2 + (dyOfRat ((k : ℚ) * h)).2)) := rfl
  rw [hdef]
  unfold dyContains
  dsimp only
  push_cast
  constructor
  · exact max_le (by linarith) (by linarith)
  · exact le_min (by linarith) (by linarith)

def dyEvalCosSum : List (ℕ × (ℤ × ℤ)) → List ℤ → ℚ → ℚ → ℤ × ℤ
  | [], _, _, _ => (0, 0)
  | (k, val) :: rest, q :: qrest, a, b =>
      dyAdd (dyMul val (dyCosIvlAt k a b q)) (dyEvalCosSum rest qrest a b)
  | (k, val) :: rest, [], a, b =>
      dyAdd (dyMul val (dyCosIvlAt k a b 0)) (dyEvalCosSum rest [] a b)

noncomputable def evalCosSumReal : List (ℕ × ℚ) → ℝ → ℝ
  | [], _ => 0
  | (k, val) :: rest, θ => (val : ℝ) * Real.cos ((k : ℝ) * θ) + evalCosSumReal rest θ

lemma dyEvalCosSum_sound (cs : List (ℕ × ℚ)) (qs : List ℤ) {a b : ℚ}
    {θ : ℝ} (hθ : (a : ℝ) ≤ θ ∧ θ ≤ (b : ℝ)) :
    dyContains (dyEvalCosSum (cs.map fun t => (t.1, dyOfRat t.2)) qs a b) (evalCosSumReal cs θ) := by
  induction cs generalizing qs with
  | nil => simp [dyEvalCosSum, evalCosSumReal, dyContains]
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    cases qs with
    | nil =>
      exact dyAdd_sound (dyMul_sound (dyOfRat_sound val) (dyCosIvlAt_sound k 0 hθ)) (ih [])
    | cons q qtl =>
      exact dyAdd_sound (dyMul_sound (dyOfRat_sound val) (dyCosIvlAt_sound k q hθ)) (ih qtl)

def checkDyCosCover (csDy : List (ℕ × (ℤ × ℤ))) (Bhi : ℤ) (cur target : ℚ) :
    List (ℚ × ℚ × List ℤ) → Bool
  | [] => decide (target ≤ cur)
  | (a, b, qs) :: rest =>
      decide (a ≤ cur) && decide (a ≤ b) &&
        decide ((dyEvalCosSum csDy qs a b).2 ≤ Bhi) &&
        checkDyCosCover csDy Bhi b target rest

theorem checkDyRealRhoCosCover_sound (cs : List (ℕ × ℚ)) (B : ℚ) (cover : List (ℚ × ℚ × List ℤ))
    (hok : checkDyCosCover (cs.map fun t => (t.1, dyOfRat t.2)) (dyOfRat B).1 0 piHiQ cover = true) :
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → evalCosSumReal cs θ ≤ (B : ℝ) := by
  have hpi_lt : Real.pi < (piHiQ : ℝ) := by
    unfold piHiQ; have := Real.pi_lt_d20; push_cast; linarith
  have hBlo : ((dyOfRat B).1 : ℝ) ≤ (B : ℝ) * (dyScale : ℝ) := (dyOfRat_sound B).1
  suffices hgen : ∀ (cov : List (ℚ × ℚ × List ℤ)) (cur target : ℚ),
      checkDyCosCover (cs.map fun t => (t.1, dyOfRat t.2)) (dyOfRat B).1 cur target cov = true →
      ∀ θ : ℝ, (cur : ℝ) ≤ θ → θ < (target : ℝ) → evalCosSumReal cs θ ≤ (B : ℝ) from
    fun θ h0 hpi => hgen cover 0 piHiQ hok θ (by simpa using h0) (hpi.trans_lt hpi_lt)
  intro cov
  induction cov with
  | nil =>
    intro cur target hok θ hlo hhi
    simp only [checkDyCosCover, decide_eq_true_eq] at hok
    have : (target : ℝ) ≤ (cur : ℝ) := Rat.cast_le.mpr hok
    linarith
  | cons hd tl ih =>
    rcases hd with ⟨a, b, qs⟩
    intro cur target hok θ hlo hhi
    simp only [checkDyCosCover, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hac, _hab⟩, hB⟩, hrest⟩
    by_cases hθb : θ ≤ (b : ℝ)
    · have hdy := dyEvalCosSum_sound cs qs ⟨(Rat.cast_le.mpr hac).trans hlo, hθb⟩
      have hBR : ((dyEvalCosSum (cs.map fun t => (t.1, dyOfRat t.2)) qs a b).2 : ℝ) ≤ ((dyOfRat B).1 : ℝ) := by
        exact_mod_cast hB
      exact le_of_mul_le_mul_right (hdy.2.trans (hBR.trans hBlo)) dyScale_posR
    · push Not at hθb
      exact ih b target hrest θ hθb.le hhi

def cosTermsRaw (Pq : List (ℕ × ℚ)) (R : ℚ) : List (ℕ × ℚ) :=
  Pq.flatMap fun t1 => Pq.map fun t2 => (t1.1 + t2.1 + 1, t1.2 * t2.2 * R ^ (t1.1 + t2.1 + 1))

def insertCosTerm (k : ℕ) (v : ℚ) : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => [(k, v)]
  | (k', v') :: rest => if k = k' then (k', v + v') :: rest else (k', v') :: insertCosTerm k v rest

def mergeCosTerms : List (ℕ × ℚ) → List (ℕ × ℚ)
  | [] => []
  | (k, v) :: rest => insertCosTerm k v (mergeCosTerms rest)

lemma evalCosSumReal_insert (k : ℕ) (v : ℚ) (l : List (ℕ × ℚ)) (θ : ℝ) :
    evalCosSumReal (insertCosTerm k v l) θ = (v : ℝ) * Real.cos ((k : ℝ) * θ) + evalCosSumReal l θ := by
  induction l with
  | nil => simp [insertCosTerm, evalCosSumReal]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold insertCosTerm
    split_ifs with hkk
    · subst hkk; simp only [evalCosSumReal, Rat.cast_add]; ring
    · simp only [evalCosSumReal, ih]; ring

lemma evalCosSumReal_merge (l : List (ℕ × ℚ)) (θ : ℝ) :
    evalCosSumReal (mergeCosTerms l) θ = evalCosSumReal l θ := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mergeCosTerms, evalCosSumReal_insert, ih, evalCosSumReal]

lemma evalCosSumReal_append (l1 l2 : List (ℕ × ℚ)) (θ : ℝ) :
    evalCosSumReal (l1 ++ l2) θ = evalCosSumReal l1 θ + evalCosSumReal l2 θ := by
  induction l1 with
  | nil => simp [evalCosSumReal]
  | cons hd tl ih => rcases hd with ⟨k, v⟩; simp only [List.cons_append, evalCosSumReal, ih, add_assoc]

lemma evalCosSumReal_cosTermsRaw (Pq : List (ℕ × ℚ)) (R : ℚ) (θ : ℝ) :
    evalCosSumReal (cosTermsRaw Pq R) θ =
      (Polynomial.aeval (((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Polynomial.X * (polyOfSparseQ Pq) ^ 2)).re := by
  set z : ℂ := ((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_pow : ∀ d : ℕ, (z ^ d).re = (R : ℝ) ^ d * Real.cos ((d : ℝ) * θ) := by
    intro d
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hexp : ((d : ℂ) * ((θ : ℂ) * Complex.I)) = (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have haeval_list : ∀ l : List (ℕ × ℚ),
      Polynomial.aeval z (polyOfSparseQ l) = (l.map fun t => ((t.2 : ℝ) : ℂ) * z ^ t.1).sum := by
    intro l
    induction l with
    | nil => simp [polyOfSparseQ]
    | cons hd tl ih =>
      rcases hd with ⟨d, c⟩
      change Polynomial.aeval z (Polynomial.C (c : ℝ) * Polynomial.X ^ d + polyOfSparseQ tl) = _
      rw [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ih]
      rfl
  have hmul_sum : ∀ (l1 l2 : List (ℕ × ℚ)),
      evalCosSumReal (l1.flatMap fun t1 => l2.map fun t2 =>
          (t1.1 + t2.1 + 1, t1.2 * t2.2 * R ^ (t1.1 + t2.1 + 1))) θ =
      (z * (l1.map fun t => ((t.2 : ℝ) : ℂ) * z ^ t.1).sum *
          (l2.map fun t => ((t.2 : ℝ) : ℂ) * z ^ t.1).sum).re := by
    intro l1
    induction l1 with
    | nil => intro l2; simp [evalCosSumReal]
    | cons hd1 tl1 ih1 =>
      intro l2
      rcases hd1 with ⟨d1, c1⟩
      simp only [List.flatMap_cons, evalCosSumReal_append, ih1 l2, List.map_cons, List.sum_cons]
      have hinner : ∀ l : List (ℕ × ℚ),
          evalCosSumReal (l.map fun t2 => (d1 + t2.1 + 1, c1 * t2.2 * R ^ (d1 + t2.1 + 1))) θ =
          (z * (((c1 : ℝ) : ℂ) * z ^ d1) * (l.map fun t => ((t.2 : ℝ) : ℂ) * z ^ t.1).sum).re := by
        intro l
        induction l with
        | nil => simp [evalCosSumReal]
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨d2, c2⟩
          simp only [List.map_cons, evalCosSumReal, List.sum_cons, mul_add, Complex.add_re, ih2]
          congr 1
          have hz_comb : z * (((c1 : ℝ) : ℂ) * z ^ d1) * (((c2 : ℝ) : ℂ) * z ^ d2) =
              (((c1 : ℝ) * (c2 : ℝ) : ℝ) : ℂ) * z ^ (d1 + d2 + 1) := by
            push_cast; rw [pow_add, pow_add, pow_one]; ring
          rw [hz_comb, Complex.re_ofReal_mul, hz_pow]
          push_cast; ring
      rw [hinner l2, mul_add, add_mul, Complex.add_re]
  rw [cosTermsRaw, hmul_sum Pq Pq]
  simp only [map_mul, Polynomial.aeval_X, sq, haeval_list, mul_assoc]

theorem checkDyRealRhoSphere_sound (Pq : List (ℕ × ℚ)) (R B : ℚ) (cover : List (ℚ × ℚ × List ℤ))
    (hR : (0 : ℚ) < R)
    (hok : checkDyCosCover ((mergeCosTerms (cosTermsRaw Pq R)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat B).1 0 piHiQ cover = true) :
    ∀ z : ℂ, ‖z‖ = (R : ℝ) → (z * (Polynomial.aeval z (polyOfSparseQ Pq)) ^ 2).re ≤ (B : ℝ) := by
  have hcos := checkDyRealRhoCosCover_sound (mergeCosTerms (cosTermsRaw Pq R)) B cover hok
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  intro z hz
  let θ0 : ℝ := Complex.arg z
  have hz_eq : z = ((R : ℝ) : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z; rw [hz] at h; exact h.symm
  have haeval : z * (Polynomial.aeval z (polyOfSparseQ Pq)) ^ 2 =
      Polynomial.aeval z (Polynomial.X * (polyOfSparseQ Pq) ^ 2) := by
    simp only [map_mul, map_pow, Polynomial.aeval_X]
  rw [haeval, hz_eq]
  have hθ_range : -Real.pi < θ0 ∧ θ0 ≤ Real.pi := ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  by_cases hθ0 : 0 ≤ θ0
  · rw [← evalCosSumReal_cosTermsRaw, ← evalCosSumReal_merge]
    exact hcos θ0 hθ0 hθ_range.2
  · push Not at hθ0
    have hneg : (Polynomial.aeval (((R : ℝ) : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I))
          (Polynomial.X * (polyOfSparseQ Pq) ^ 2)).re =
        (Polynomial.aeval (((R : ℝ) : ℂ) * Complex.exp (((-θ0 : ℝ) : ℂ) * Complex.I))
          (Polynomial.X * (polyOfSparseQ Pq) ^ 2)).re := by
      rw [← evalCosSumReal_cosTermsRaw, ← evalCosSumReal_cosTermsRaw]
      have heven : ∀ l : List (ℕ × ℚ), evalCosSumReal l θ0 = evalCosSumReal l (-θ0) := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨k, v⟩
          simp only [evalCosSumReal, ih, mul_neg, Real.cos_neg]
      exact heven _
    rw [hneg, ← evalCosSumReal_cosTermsRaw, ← evalCosSumReal_merge]
    exact hcos (-θ0) (by linarith) (by linarith)


def dyZqLamLit (k : Fin 9) : ℤ × ℤ := match k.val with
  | 0 => (75557863725914323419136, 75557863725914323419136)
  | 1 => (151115727451828646838272, 151115727451828646838272)
  | 2 => (302231454903657293676544, 302231454903657293676544)
  | 3 => (604462909807314587353088, 604462909807314587353088)
  | 4 => (1208925819614629174706176, 1208925819614629174706176)
  | 5 => (2417851639229258349412352, 2417851639229258349412352)
  | 6 => (4835703278458516698824704, 4835703278458516698824704)
  | 7 => (9671406556917033397649408, 9671406556917033397649408)
  | _ => (19342813113834066795298816, 19342813113834066795298816)

def dyZq4Lam2Lit (k : Fin 9) : ℤ × ℤ := match k.val with
  | 0 => (18889465931478580854784, 18889465931478580854784)
  | 1 => (75557863725914323419136, 75557863725914323419136)
  | 2 => (302231454903657293676544, 302231454903657293676544)
  | 3 => (1208925819614629174706176, 1208925819614629174706176)
  | 4 => (4835703278458516698824704, 4835703278458516698824704)
  | 5 => (19342813113834066795298816, 19342813113834066795298816)
  | 6 => (77371252455336267181195264, 77371252455336267181195264)
  | 7 => (309485009821345068724781056, 309485009821345068724781056)
  | _ => (1237940039285380274899124224, 1237940039285380274899124224)

private lemma dyZqLamLit_eq : ∀ k : Fin 9, dyZqLamLit k = dyOfRat ((2 : ℚ) ^ k.val / 16) := by
  decide +kernel

private lemma dyZq4Lam2Lit_eq :
    ∀ k : Fin 9, dyZq4Lam2Lit k = dyOfRat (4 * ((2 : ℚ) ^ k.val / 16) * ((2 : ℚ) ^ k.val / 16)) := by
  decide +kernel

lemma dyZqLamLit_sound (k : Fin 9) : dyContains (dyZqLamLit k) (zqLam k) := by
  rw [dyZqLamLit_eq k]
  simpa [zqLam] using dyOfRat_sound ((2 : ℚ) ^ k.val / 16)

lemma dyZq4Lam2Lit_sound (k : Fin 9) : dyContains (dyZq4Lam2Lit k) (4 * zqLam k ^ 2) := by
  rw [dyZq4Lam2Lit_eq k]
  have h := dyOfRat_sound (4 * ((2 : ℚ) ^ k.val / 16) * ((2 : ℚ) ^ k.val / 16))
  have heq : ((4 * ((2 : ℚ) ^ k.val / 16) * ((2 : ℚ) ^ k.val / 16) : ℚ) : ℝ) = 4 * zqLam k ^ 2 := by
    unfold zqLam; push_cast; ring
  rwa [heq] at h

def dyExpNegUnit (y : ℤ × ℤ) : ℤ × ℤ :=
  let y2 := dySqNonneg y
  let y3 := dyMul y y2
  let y4 := dySqNonneg y2
  let y5 := dyMul y y4
  let y6 := dyMul y2 y4
  let y7 := dyMul y y6
  let t6 := dyAdd (dySub (dyAdd (dySub (dyAdd (dySub (dyScale, dyScale) y) (dyDivPosInt 2 y2))
    (dyDivPosInt 6 y3)) (dyDivPosInt 24 y4)) (dyDivPosInt 120 y5)) (dyDivPosInt 720 y6)
  let t7 := dySub t6 (dyDivPosInt 5040 y7)
  (intMax 0 t7.1, t6.2)

lemma dyExpNegUnit_sound {y : ℤ × ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hy : dyContains y x) :
    dyContains (dyExpNegUnit y) (Real.exp (-x)) := by
  have hy2 := dySqNonneg_sound hx0 hy
  have hy3 : dyContains (dyMul y (dySqNonneg y)) (x ^ 3) := by
    have h := dyMul_sound hy hy2; have heq : x * x ^ 2 = x ^ 3 := by ring
    rwa [heq] at h
  have hy4 : dyContains (dySqNonneg (dySqNonneg y)) (x ^ 4) := by
    have h := dySqNonneg_sound (sq_nonneg x) hy2; have heq : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rwa [heq] at h
  have hy5 : dyContains (dyMul y (dySqNonneg (dySqNonneg y))) (x ^ 5) := by
    have h := dyMul_sound hy hy4; have heq : x * x ^ 4 = x ^ 5 := by ring
    rwa [heq] at h
  have hy6 : dyContains (dyMul (dySqNonneg y) (dySqNonneg (dySqNonneg y))) (x ^ 6) := by
    have h := dyMul_sound hy2 hy4; have heq : x ^ 2 * x ^ 4 = x ^ 6 := by ring
    rwa [heq] at h
  have hy7 : dyContains (dyMul y (dyMul (dySqNonneg y) (dySqNonneg (dySqNonneg y)))) (x ^ 7) := by
    have h := dyMul_sound hy hy6; have heq : x * x ^ 6 = x ^ 7 := by ring
    rwa [heq] at h
  have h1 : dyContains (dyScale, dyScale) (1 : ℝ) := by simp [dyContains]
  have ht6 := dyAdd_sound (dySub_sound (dyAdd_sound (dySub_sound (dyAdd_sound (dySub_sound h1 hy)
    (dyDivPosInt_sound (by omega : (0 : ℤ) < 2) hy2))
    (dyDivPosInt_sound (by omega : (0 : ℤ) < 6) hy3))
    (dyDivPosInt_sound (by omega : (0 : ℤ) < 24) hy4))
    (dyDivPosInt_sound (by omega : (0 : ℤ) < 120) hy5))
    (dyDivPosInt_sound (by omega : (0 : ℤ) < 720) hy6)
  have ht7 := dySub_sound ht6 (dyDivPosInt_sound (by omega : (0 : ℤ) < 5040) hy7)
  have hloR := exp_neg_ge_taylor7 hx0
  have hhiR := exp_neg_le_taylor6 hx0
  have hS := dyScale_posR
  unfold dyExpNegUnit dyContains at *
  dsimp only at ht6 ht7 ⊢
  constructor
  · unfold intMax; split_ifs
    · have heq7 : (1 : ℝ) - x + x ^ 2 / ((2 : ℤ) : ℝ) - x ^ 3 / ((6 : ℤ) : ℝ) + x ^ 4 / ((24 : ℤ) : ℝ) -
          x ^ 5 / ((120 : ℤ) : ℝ) + x ^ 6 / ((720 : ℤ) : ℝ) - x ^ 7 / ((5040 : ℤ) : ℝ) ≤ Real.exp (-x) := by
        push_cast; exact hloR
      exact ht7.1.trans (mul_le_mul_of_nonneg_right heq7 hS.le)
    · push_cast; exact mul_nonneg (Real.exp_pos _).le hS.le
  · have heq6 : Real.exp (-x) ≤ (1 : ℝ) - x + x ^ 2 / ((2 : ℤ) : ℝ) - x ^ 3 / ((6 : ℤ) : ℝ) +
        x ^ 4 / ((24 : ℤ) : ℝ) - x ^ 5 / ((120 : ℤ) : ℝ) + x ^ 6 / ((720 : ℤ) : ℝ) := by
      push_cast; exact hhiR
    exact (mul_le_mul_of_nonneg_right heq6 hS.le).trans ht6.2

def dyZqExpPtList (tDy : ℤ × ℤ) : List (ℤ × ℤ) :=
  let y := dyDivPosInt 1024 (dySqNonneg tDy)
  let e0 := dyExpNegUnit y
  let u0 := dyPow64 e0
  let u1 := dySqNonneg u0
  let u2 := dySqNonneg u1
  let u3 := dySqNonneg u2
  let u4 := dySqNonneg u3
  let u5 := dySqNonneg u4
  let u6 := dySqNonneg u5
  let u7 := dySqNonneg u6
  let u8 := dySqNonneg u7
  [u0, u1, u2, u3, u4, u5, u6, u7, u8]

lemma dyZqExpPtList_sound {tDy : ℤ × ℤ} {t : ℝ} (ht0 : 0 ≤ t) (ht : dyContains tDy t) (k : Fin 9) :
    dyContains ((dyZqExpPtList tDy).getD k.val (0, 0)) (Real.exp (-zqLam k * t ^ 2)) := by
  have hy : dyContains (dyDivPosInt 1024 (dySqNonneg tDy)) (t ^ 2 / 1024) := by
    have h := dyDivPosInt_sound (by omega : (0 : ℤ) < 1024) (dySqNonneg_sound ht0 ht)
    simpa only [Int.cast_ofNat] using h
  have he0 := dyExpNegUnit_sound (by positivity : (0 : ℝ) ≤ t ^ 2 / 1024) hy
  have hu0_eq : (Real.exp (-(t ^ 2 / 1024))) ^ 64 = Real.exp (-(1 / 16 : ℝ) * t ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hu0 : dyContains (dyPow64 (dyExpNegUnit (dyDivPosInt 1024 (dySqNonneg tDy))))
      (Real.exp (-(1 / 16 : ℝ) * t ^ 2)) := by
    rw [← hu0_eq]; exact dyPow64_sound (Real.exp_pos _).le he0
  have hstep : ∀ {I : ℤ × ℤ} {c : ℝ},
      dyContains I (Real.exp (-c * t ^ 2)) →
      dyContains (dySqNonneg I) (Real.exp (-(2 * c) * t ^ 2)) := by
    intro I c hI
    have hsq := dySqNonneg_sound (Real.exp_pos _).le hI
    have heq : (Real.exp (-c * t ^ 2)) ^ 2 = Real.exp (-(2 * c) * t ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rwa [heq] at hsq
  have hu1 := hstep hu0
  have hu2 := hstep hu1
  have hu3 := hstep hu2
  have hu4 := hstep hu3
  have hu5 := hstep hu4
  have hu6 := hstep hu5
  have hu7 := hstep hu6
  have hu8 := hstep hu7
  fin_cases k <;> simp only [dyZqExpPtList, List.getD_cons_zero, List.getD_cons_succ]
  · convert hu0 using 2; unfold zqLam; norm_num
  · convert hu1 using 2; unfold zqLam; norm_num
  · convert hu2 using 2; unfold zqLam; norm_num
  · convert hu3 using 2; unfold zqLam; norm_num
  · convert hu4 using 2; unfold zqLam; norm_num
  · convert hu5 using 2; unfold zqLam; norm_num
  · convert hu6 using 2; unfold zqLam; norm_num
  · convert hu7 using 2; unfold zqLam; norm_num
  · convert hu8 using 2; unfold zqLam; norm_num

def dyZipExpIvl : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], _ => []
  | _, [] => []
  | p :: ps, q :: qs => (p.1, q.2) :: dyZipExpIvl ps qs

lemma dyZipExpIvl_getD : ∀ (l1 l2 : List (ℤ × ℤ)) (i : ℕ), i < l1.length → i < l2.length →
    (dyZipExpIvl l1 l2).getD i (0, 0) = ((l1.getD i (0, 0)).1, (l2.getD i (0, 0)).2)
  | [], _, _, h1, _ => by simp at h1
  | _, [], _, _, h2 => by simp at h2
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: ps, _ :: qs, i + 1, h1, h2 => by
      simp only [List.length_cons] at h1 h2
      simpa [dyZipExpIvl] using dyZipExpIvl_getD ps qs i (by omega) (by omega)

lemma dyZipExpIvl_sound {aDy bDy : ℤ × ℤ} {a b t : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (ha : dyContains aDy a) (hb : dyContains bDy b)
    (ht : a ≤ t ∧ t ≤ b) (k : Fin 9) :
    dyContains ((dyZipExpIvl (dyZqExpPtList bDy) (dyZqExpPtList aDy)).getD k.val (0, 0))
      (Real.exp (-zqLam k * t ^ 2)) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have h1 := dyZqExpPtList_sound hb0 hb k
  have h2 := dyZqExpPtList_sound ha0 ha k
  have hlen1 : k.val < (dyZqExpPtList bDy).length := by simp [dyZqExpPtList]
  have hlen2 : k.val < (dyZqExpPtList aDy).length := by simp [dyZqExpPtList]
  rw [dyZipExpIvl_getD _ _ k.val hlen1 hlen2]
  have hlam : 0 < zqLam k := zqLam_pos k
  have hsq1 : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.1, ht.2, ha0]
  have hsq2 : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, ht.2, ha0]
  have hlo : Real.exp (-zqLam k * b ^ 2) ≤ Real.exp (-zqLam k * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hsq1, hlam])
  have hhi : Real.exp (-zqLam k * t ^ 2) ≤ Real.exp (-zqLam k * a ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hsq2, hlam])
  have hS := dyScale_posR
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hlo hS.le),
         (mul_le_mul_of_nonneg_right hhi hS.le).trans h2.2⟩

noncomputable def mkZqC (cre cim : Fin 28 → ℚ) : Fin 28 → ℂ :=
  fun i => ((cre i : ℝ) : ℂ) + ((cim i : ℝ) : ℂ) * Complex.I

lemma sum_fin28_eq {M : Type*} [AddCommMonoid M] (f : Fin 28 → M) :
    (∑ i : Fin 28, f i) =
      f 0 + ∑ k : Fin 9,
        (f ⟨1 + k.val, by omega⟩ + f ⟨10 + k.val, by omega⟩ + f ⟨19 + k.val, by omega⟩) := by
  let g : ℕ → M := fun j => if h : j < 28 then f ⟨j, h⟩ else 0
  have h28 : (∑ i : Fin 28, f i) = ∑ j ∈ Finset.range 28, g j := by
    rw [← Fin.sum_univ_eq_sum_range g 28]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g, i.isLt]
  have hsplit : ∑ j ∈ Finset.range 28, g j =
      g 0 + (∑ k ∈ Finset.range 9, g (1 + k)) + (∑ k ∈ Finset.range 9, g (10 + k)) +
        (∑ k ∈ Finset.range 9, g (19 + k)) := by
    rw [show (28 : ℕ) = ((1 + 9) + 9) + 9 by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  rw [h28, hsplit]
  have h9 : ∀ (a : ℕ) (ha : a + 9 ≤ 28),
      (∑ k ∈ Finset.range 9, g (a + k)) = ∑ k : Fin 9, f ⟨a + k.val, by omega⟩ := by
    intro a ha
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (a + k)) 9]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlt : a + k.val < 28 := by omega
    simp [g, hlt]
  rw [h9 1 (by omega), h9 10 (by omega), h9 19 (by omega)]
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [add_assoc]

def dyZqRadialReImAt (cRe cIm : Fin 28 → ℤ × ℤ) (t1 : ℤ × ℤ) (eList : List (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let t2 := dySqNonneg t1
  let t3 := dyMul t1 t2
  let t5 := dyMul t3 t2
  let step : (ℤ × ℤ) × (ℤ × ℤ) → Fin 9 → (ℤ × ℤ) × (ℤ × ℤ) := fun acc k =>
    let uk := eList.getD k.val (0, 0)
    let b1 := dyMul t1 uk
    let b3 := dyMul t3 uk
    let b5 := dyMul t5 uk
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    let rAcc := dyAdd acc.1 (dyAdd (dyMul (cRe i1) b1) (dyAdd (dyMul (cRe i2) b3) (dyMul (cRe i3) b5)))
    let iAcc := dyAdd acc.2 (dyAdd (dyMul (cIm i1) b1) (dyAdd (dyMul (cIm i2) b3) (dyMul (cIm i3) b5)))
    (rAcc, iAcc)
  (List.finRange 9).foldl step (cRe 0, cIm 0)

lemma dyZqRadialReImAt_sound (cre cim : Fin 28 → ℚ) (cRe cIm : Fin 28 → ℤ × ℤ)
    (hcRe : ∀ i, dyContains (cRe i) (cre i : ℝ)) (hcIm : ∀ i, dyContains (cIm i) (cim i : ℝ))
    {t1 : ℤ × ℤ} {eList : List (ℤ × ℤ)} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : dyContains t1 t)
    (he : ∀ k : Fin 9, dyContains (eList.getD k.val (0, 0)) (Real.exp (-zqLam k * t ^ 2))) :
    let res := dyZqRadialReImAt cRe cIm t1 eList
    dyContains res.1 (zqRadial (mkZqC cre cim) t).re ∧
    dyContains res.2 (zqRadial (mkZqC cre cim) t).im := by
  have ht2 := dySqNonneg_sound ht0 ht1
  have ht3 : dyContains (dyMul t1 (dySqNonneg t1)) (t ^ 3) := by
    simpa [pow_succ, pow_two, mul_assoc] using dyMul_sound ht1 ht2
  have ht5 : dyContains (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) (t ^ 5) := by
    have h := dyMul_sound ht3 ht2
    have heq : t ^ 3 * t ^ 2 = t ^ 5 := by ring
    rwa [heq] at h
  let t3 := dyMul t1 (dySqNonneg t1)
  let t5 := dyMul t3 (dySqNonneg t1)
  let step : (ℤ × ℤ) × (ℤ × ℤ) → Fin 9 → (ℤ × ℤ) × (ℤ × ℤ) := fun acc k =>
    let uk := eList.getD k.val (0, 0)
    let b1 := dyMul t1 uk
    let b3 := dyMul t3 uk
    let b5 := dyMul t5 uk
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    (dyAdd acc.1 (dyAdd (dyMul (cRe i1) b1) (dyAdd (dyMul (cRe i2) b3) (dyMul (cRe i3) b5))),
     dyAdd acc.2 (dyAdd (dyMul (cIm i1) b1) (dyAdd (dyMul (cIm i2) b3) (dyMul (cIm i3) b5))))
  let rTerm : Fin 9 → ℝ := fun k =>
    (cre ⟨1 + k.val, by omega⟩ : ℝ) * (t * Real.exp (-zqLam k * t ^ 2)) +
    ((cre ⟨10 + k.val, by omega⟩ : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) +
     (cre ⟨19 + k.val, by omega⟩ : ℝ) * (t ^ 5 * Real.exp (-zqLam k * t ^ 2)))
  let iTerm : Fin 9 → ℝ := fun k =>
    (cim ⟨1 + k.val, by omega⟩ : ℝ) * (t * Real.exp (-zqLam k * t ^ 2)) +
    ((cim ⟨10 + k.val, by omega⟩ : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) +
     (cim ⟨19 + k.val, by omega⟩ : ℝ) * (t ^ 5 * Real.exp (-zqLam k * t ^ 2)))
  have hfold : ∀ (l : List (Fin 9)) (acc : (ℤ × ℤ) × (ℤ × ℤ)) (rv iv : ℝ),
      dyContains acc.1 rv → dyContains acc.2 iv →
      dyContains (l.foldl step acc).1 (rv + (l.map rTerm).sum) ∧
      dyContains (l.foldl step acc).2 (iv + (l.map iTerm).sum) := by
    intro l
    induction l with
    | nil => intro acc rv iv hr hi; simpa using ⟨hr, hi⟩
    | cons k tl ih =>
      intro acc rv iv hr hi
      have huk := he k
      have hb1 := dyMul_sound ht1 huk
      have hb3 := dyMul_sound ht3 huk
      have hb5 := dyMul_sound ht5 huk
      have hr' : dyContains (step acc k).1 (rv + rTerm k) :=
        dyAdd_sound hr (dyAdd_sound (dyMul_sound (hcRe _) hb1)
          (dyAdd_sound (dyMul_sound (hcRe _) hb3) (dyMul_sound (hcRe _) hb5)))
      have hi' : dyContains (step acc k).2 (iv + iTerm k) :=
        dyAdd_sound hi (dyAdd_sound (dyMul_sound (hcIm _) hb1)
          (dyAdd_sound (dyMul_sound (hcIm _) hb3) (dyMul_sound (hcIm _) hb5)))
      simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using
        ih (step acc k) (rv + rTerm k) (iv + iTerm k) hr' hi'
  have hmain := hfold (List.finRange 9) (cRe 0, cIm 0) (cre 0 : ℝ) (cim 0 : ℝ) (hcRe 0) (hcIm 0)
  have hre_eq : (zqRadial (mkZqC cre cim) t).re = (cre 0 : ℝ) + ((List.finRange 9).map rTerm).sum := by
    unfold zqRadial; rw [Complex.re_sum]
    have hpt : ∀ i : Fin 28, (mkZqC cre cim i * (zqRadialIdx i t : ℂ)).re = (cre i : ℝ) * zqRadialIdx i t := by
      intro i; simp [mkZqC]
    simp_rw [hpt]; rw [sum_fin28_eq]
    have hsum9 : ((List.finRange 9).map rTerm).sum = ∑ k : Fin 9, rTerm k := by rw [Fin.sum_univ_def]
    rw [hsum9]; congr 1
    · simp [zqRadialIdx]
    · refine Finset.sum_congr rfl fun k _ => ?_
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
      simp only [zqRadialIdx, rTerm, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
        hidx1, hidx2, hidx3]; ring
  have him_eq : (zqRadial (mkZqC cre cim) t).im = (cim 0 : ℝ) + ((List.finRange 9).map iTerm).sum := by
    unfold zqRadial; rw [Complex.im_sum]
    have hpt : ∀ i : Fin 28, (mkZqC cre cim i * (zqRadialIdx i t : ℂ)).im = (cim i : ℝ) * zqRadialIdx i t := by
      intro i; simp [mkZqC]
    simp_rw [hpt]; rw [sum_fin28_eq]
    have hsum9 : ((List.finRange 9).map iTerm).sum = ∑ k : Fin 9, iTerm k := by rw [Fin.sum_univ_def]
    rw [hsum9]; congr 1
    · simp [zqRadialIdx]
    · refine Finset.sum_congr rfl fun k _ => ?_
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
      simp only [zqRadialIdx, iTerm, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
        hidx1, hidx2, hidx3]; ring
  rw [hre_eq, him_eq]
  exact hmain

theorem chord_convexity_bound {N N' N'' : ℝ → ℝ} {a b K : ℝ} (_hab : a ≤ b) (hK : 0 ≤ K)
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt N (N' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt N' (N'' x) x)
    (hlo : ∀ x ∈ Set.Icc a b, -K ≤ N'' x) :
    ∀ t ∈ Set.Icc a b, N t ≤ max (N a) (N b) + (K / 8) * (b - a) ^ 2 := by
  let g : ℝ → ℝ := fun x => N x + (K / 2) * (x - a) * (x - b)
  let g' : ℝ → ℝ := fun x => N' x + K * (x - (a + b) / 2)
  have hg1 : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hq : HasDerivAt (fun u : ℝ => (K / 2) * (u - a) * (u - b)) (K * (x - (a + b) / 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ => u - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 : HasDerivAt (fun u : ℝ => u - b) 1 x := (hasDerivAt_id x).sub_const b
      convert (h1.const_mul (K / 2)).mul h2 using 1; ring
    exact (hd1 x hx).add hq
  have hg2 : ∀ x ∈ Set.Icc a b, HasDerivAt g' (N'' x + K) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ => K * (u - (a + b) / 2)) K x := by
      have h := ((hasDerivAt_id x).sub_const ((a + b) / 2)).const_mul K
      change HasDerivAt (fun u : ℝ => K * (u - (a + b) / 2)) (K * 1) x at h
      rwa [mul_one] at h
    exact (hd2 x hx).add h1
  have hg'_mono : MonotoneOn g' (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hg2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Set.Icc a b := interior_subset hx
    rw [(hg2 x hx').deriv]
    linarith [hlo x hx']
  intro t ht
  have hg_le : g t ≤ max (N a) (N b) := by
    by_contra hgt
    push Not at hgt
    have hga : g a = N a := by simp [g]
    have hgb : g b = N b := by simp [g]
    have hta : a < t := by
      rcases eq_or_lt_of_le ht.1 with heq | h
      · rw [← heq] at hgt; linarith [le_max_left (N a) (N b)]
      · exact h
    have htb : t < b := by
      rcases eq_or_lt_of_le ht.2 with heq | h
      · rw [heq] at hgt; linarith [le_max_right (N a) (N b)]
      · exact h
    have hm1 : ∃ c₁ ∈ Set.Ioo a t, g' c₁ = (g t - g a) / (t - a) :=
      exists_hasDerivAt_eq_slope g g' hta
        (fun x hx => (hg1 x ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun x hx => hg1 x ⟨hx.1.le, hx.2.le.trans ht.2⟩)
    have hm2 : ∃ c₂ ∈ Set.Ioo t b, g' c₂ = (g b - g t) / (b - t) :=
      exists_hasDerivAt_eq_slope g g' htb
        (fun x hx => (hg1 x ⟨ht.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
        (fun x hx => hg1 x ⟨ht.1.trans hx.1.le, hx.2.le⟩)
    obtain ⟨c₁, hc₁, hgc₁⟩ := hm1
    obtain ⟨c₂, hc₂, hgc₂⟩ := hm2
    have hpos : 0 < g' c₁ := by
      rw [hgc₁, hga]
      exact div_pos (by linarith [le_max_left (N a) (N b)]) (by linarith)
    have hneg : g' c₂ < 0 := by
      rw [hgc₂, hgb]
      exact div_neg_of_neg_of_pos (by linarith [le_max_right (N a) (N b)]) (by linarith)
    have hmono := hg'_mono ⟨hc₁.1.le, hc₁.2.le.trans ht.2⟩ ⟨ht.1.trans hc₂.1.le, hc₂.2.le⟩
      (hc₁.2.trans hc₂.1).le
    linarith
  have hquad : -((K / 2) * (t - a) * (t - b)) ≤ (K / 8) * (b - a) ^ 2 := by
    have hsq : 0 ≤ ((t - a) - (b - t)) ^ 2 := sq_nonneg _
    nlinarith
  dsimp only [g] at hg_le
  linarith

noncomputable def zqBasisD1 (p : ℕ) (lam t : ℝ) : ℝ :=
  ((p : ℝ) * t ^ (p - 1) - 2 * lam * t ^ (p + 1)) * Real.exp (-lam * t ^ 2)

noncomputable def zqBasisD2 (p : ℕ) (lam t : ℝ) : ℝ :=
  ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * t ^ (p - 2) - (4 * (p : ℝ) + 2) * lam * t ^ p +
    4 * lam ^ 2 * t ^ (p + 2)) * Real.exp (-lam * t ^ 2)

lemma hasDerivAt_zqBasis0 {p : ℕ} (_hp : 1 ≤ p) (lam t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ p * Real.exp (-lam * x ^ 2)) (zqBasisD1 p lam t) t := by
  have h1 := hasDerivAt_pow p t
  have h2 := ((hasDerivAt_pow 2 t).const_mul (-lam)).exp
  convert h1.mul h2 using 1
  unfold zqBasisD1
  have hpow : t ^ p * t = t ^ (p + 1) := by rw [pow_succ]
  simp only [Nat.cast_ofNat]
  linear_combination (-2 * lam * Real.exp (-lam * t ^ 2)) * hpow

lemma hasDerivAt_zqBasis1 {p : ℕ} (hp : p = 1 ∨ p = 3 ∨ p = 5) (lam t : ℝ) :
    HasDerivAt (fun x : ℝ => zqBasisD1 p lam x) (zqBasisD2 p lam t) t := by
  unfold zqBasisD1 zqBasisD2
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-lam * x ^ 2))
      (Real.exp (-lam * t ^ 2) * (-lam * (2 * t))) t := by
    have h := ((hasDerivAt_pow 2 t).const_mul (-lam)).exp
    convert h using 1; norm_num
  rcases hp with rfl | rfl | rfl
  · have hpoly : HasDerivAt (fun x : ℝ => ((1 : ℕ) : ℝ) * x ^ (1 - 1) - 2 * lam * x ^ (1 + 1)) (-4 * lam * t) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).const_mul (2 * lam))
      have heq : (fun x : ℝ => ((1 : ℕ) : ℝ) * x ^ (1 - 1) - 2 * lam * x ^ (1 + 1)) =
          fun x => (1 : ℝ) - 2 * lam * x ^ 2 := by ext x; simp
      rw [heq]; convert h using 1; norm_num; ring
    have hm := hpoly.fun_mul hexp
    convert hm using 1; norm_num; ring
  · have hpoly : HasDerivAt (fun x : ℝ => ((3 : ℕ) : ℝ) * x ^ (3 - 1) - 2 * lam * x ^ (3 + 1))
        (6 * t - 8 * lam * t ^ 3) t := by
      have h := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).fun_sub ((hasDerivAt_pow 4 t).const_mul (2 * lam))
      have heq : (fun x : ℝ => ((3 : ℕ) : ℝ) * x ^ (3 - 1) - 2 * lam * x ^ (3 + 1)) =
          fun x => (3 : ℝ) * x ^ 2 - 2 * lam * x ^ 4 := by ext x; norm_num
      rw [heq]; convert h using 1; norm_num; ring
    have hm := hpoly.fun_mul hexp
    convert hm using 1; norm_num; ring
  · have hpoly : HasDerivAt (fun x : ℝ => ((5 : ℕ) : ℝ) * x ^ (5 - 1) - 2 * lam * x ^ (5 + 1))
        (20 * t ^ 3 - 12 * lam * t ^ 5) t := by
      have h := ((hasDerivAt_pow 4 t).const_mul (5 : ℝ)).fun_sub ((hasDerivAt_pow 6 t).const_mul (2 * lam))
      have heq : (fun x : ℝ => ((5 : ℕ) : ℝ) * x ^ (5 - 1) - 2 * lam * x ^ (5 + 1)) =
          fun x => (5 : ℝ) * x ^ 4 - 2 * lam * x ^ 6 := by ext x; norm_num
      rw [heq]; convert h using 1; norm_num; ring
    have hm := hpoly.fun_mul hexp
    convert hm using 1; norm_num; ring

def dyZqRadialD2With (cRe cIm : Fin 28 → ℤ × ℤ) (t1 : ℤ × ℤ) (eList : List (ℤ × ℤ)) :
    ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let t2 := dySqNonneg t1
  let t3 := dyMul t1 t2
  let t5 := dyMul t3 t2
  let t7 := dyMul t5 t2
  let step : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) → Fin 9 →
      ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) := fun acc k =>
    let lam := dyZqLamLit k
    let lam2 := dyZq4Lam2Lit k
    let uk := eList.getD k.val (0, 0)
    let b1 := dyMul t1 uk
    let b3 := dyMul t3 uk
    let b5 := dyMul t5 uk
    let b7 := dyMul t7 uk
    let d2_1 := dySub (dyMul lam2 b3) (dyScaleInt 6 (dyMul lam b1))
    let d2_3 := dyAdd (dySub (dyScaleInt 6 b1) (dyScaleInt 14 (dyMul lam b3))) (dyMul lam2 b5)
    let d2_5 := dyAdd (dySub (dyScaleInt 20 b3) (dyScaleInt 22 (dyMul lam b5))) (dyMul lam2 b7)
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    let r0 := dyAdd acc.1.1 (dyAdd (dyMul (cRe i1) b1) (dyAdd (dyMul (cRe i2) b3) (dyMul (cRe i3) b5)))
    let i0 := dyAdd acc.1.2 (dyAdd (dyMul (cIm i1) b1) (dyAdd (dyMul (cIm i2) b3) (dyMul (cIm i3) b5)))
    let r2 := dyAdd acc.2.1 (dyAdd (dyMul (cRe i1) d2_1) (dyAdd (dyMul (cRe i2) d2_3) (dyMul (cRe i3) d2_5)))
    let i2' := dyAdd acc.2.2 (dyAdd (dyMul (cIm i1) d2_1) (dyAdd (dyMul (cIm i2) d2_3) (dyMul (cIm i3) d2_5)))
    ((r0, i0), (r2, i2'))
  (List.finRange 9).foldl step ((cRe 0, cIm 0), ((0, 0), (0, 0)))

def dyZqNormSqAt (cRe cIm : Fin 28 → ℤ × ℤ) (tDy : ℤ × ℤ) (eList : List (ℤ × ℤ)) : ℤ :=
  let res := dyZqRadialReImAt cRe cIm tDy eList
  (dyAdd (dySq res.1) (dySq res.2)).2

def checkDyZqChordGridAux (cRe cIm : Fin 28 → ℤ × ℤ) (tEnd : ℚ)
    (cur : ℚ) (curDy : ℤ × ℤ) (eCur : List (ℤ × ℤ)) (nCurHi : ℤ) : List ℚ → Bool
  | [] => decide (tEnd ≤ cur)
  | b :: rest =>
      let bDy := dyOfRat b
      let eB := dyZqExpPtList bDy
      let nbHi := dyZqNormSqAt cRe cIm bDy eB
      let eIvl := dyZipExpIvl eB eCur
      let d2 := dyZqRadialD2With cRe cIm (curDy.1, bDy.2) eIvl
      let n2Lo := 2 * (dyAdd (dyMul d2.1.1 d2.2.1) (dyMul d2.1.2 d2.2.2)).1
      let K := intMax 0 (-n2Lo)
      let h2 := (dyDivPosInt 8 (dySqNonneg (dySub bDy curDy))).2
      let corr := dyHi (K * h2)
      decide (cur ≤ b) && intLe (intMax nCurHi nbHi + corr) dyScale &&
        checkDyZqChordGridAux cRe cIm tEnd b bDy eB nbHi rest

def checkDyZqChordGridRange (cRe cIm : Fin 28 → ℤ × ℤ) (tStart tEnd : ℚ) (grid : List ℚ) : Bool :=
  let sDy := dyOfRat tStart
  let eS := dyZqExpPtList sDy
  checkDyZqChordGridAux cRe cIm tEnd tStart sDy eS (dyZqNormSqAt cRe cIm sDy eS) grid

private lemma intLe_true_le {x y : ℤ} (h : intLe x y = true) : x ≤ y := by
  unfold intLe at h
  cases hdiff : y - x with
  | ofNat n => have : 0 ≤ y - x := by rw [hdiff]; exact Int.natCast_nonneg n
               omega
  | negSucc _ => rw [hdiff] at h; simp [intNonneg] at h

private lemma intLe_false_gt {x y : ℤ} (h : ¬ intLe x y = true) : y < x := by
  unfold intLe at h
  cases hdiff : y - x with
  | ofNat _ => exfalso; apply h; rw [hdiff]; rfl
  | negSucc n => have : y - x < 0 := by rw [hdiff]; exact Int.negSucc_lt_zero n
                 omega

private lemma left_le_intMax_cv (x y : ℤ) : x ≤ intMax x y := by
  unfold intMax; split_ifs with h
  · exact intLe_true_le h
  · exact le_rfl

private lemma right_le_intMax_cv (x y : ℤ) : y ≤ intMax x y := by
  unfold intMax; split_ifs with h
  · exact le_rfl
  · exact (intLe_false_gt h).le

theorem checkDyZqChordGridRange_sound (cre cim : Fin 28 → ℚ) (cRe cIm : Fin 28 → ℤ × ℤ)
    (hcRe : ∀ i, cRe i = dyOfRat (cre i)) (hcIm : ∀ i, cIm i = dyOfRat (cim i))
    (tStart tEnd : ℚ) (htStart : 0 ≤ tStart) (grid : List ℚ)
    (hok : checkDyZqChordGridRange cRe cIm tStart tEnd grid = true) :
    ∀ t : ℝ, (tStart : ℝ) ≤ t → t < (tEnd : ℝ) → ‖zqRadial (mkZqC cre cim) t‖ ≤ 1 := by
  have hcRe_dy : ∀ i, dyContains (cRe i) (cre i : ℝ) := fun i => by rw [hcRe i]; exact dyOfRat_sound _
  have hcIm_dy : ∀ i, dyContains (cIm i) (cim i : ℝ) := fun i => by rw [hcIm i]; exact dyOfRat_sound _
  let R : ℝ → ℝ := fun t => (zqRadial (mkZqC cre cim) t).re
  let I : ℝ → ℝ := fun t => (zqRadial (mkZqC cre cim) t).im
  let R' : ℝ → ℝ := fun t => ∑ k : Fin 9,
    ((cre ⟨1 + k.val, by omega⟩ : ℝ) * zqBasisD1 1 (zqLam k) t +
     (cre ⟨10 + k.val, by omega⟩ : ℝ) * zqBasisD1 3 (zqLam k) t +
     (cre ⟨19 + k.val, by omega⟩ : ℝ) * zqBasisD1 5 (zqLam k) t)
  let I' : ℝ → ℝ := fun t => ∑ k : Fin 9,
    ((cim ⟨1 + k.val, by omega⟩ : ℝ) * zqBasisD1 1 (zqLam k) t +
     (cim ⟨10 + k.val, by omega⟩ : ℝ) * zqBasisD1 3 (zqLam k) t +
     (cim ⟨19 + k.val, by omega⟩ : ℝ) * zqBasisD1 5 (zqLam k) t)
  let R'' : ℝ → ℝ := fun t => ∑ k : Fin 9,
    ((cre ⟨1 + k.val, by omega⟩ : ℝ) * zqBasisD2 1 (zqLam k) t +
     (cre ⟨10 + k.val, by omega⟩ : ℝ) * zqBasisD2 3 (zqLam k) t +
     (cre ⟨19 + k.val, by omega⟩ : ℝ) * zqBasisD2 5 (zqLam k) t)
  let I'' : ℝ → ℝ := fun t => ∑ k : Fin 9,
    ((cim ⟨1 + k.val, by omega⟩ : ℝ) * zqBasisD2 1 (zqLam k) t +
     (cim ⟨10 + k.val, by omega⟩ : ℝ) * zqBasisD2 3 (zqLam k) t +
     (cim ⟨19 + k.val, by omega⟩ : ℝ) * zqBasisD2 5 (zqLam k) t)
  have hR_eq : ∀ t : ℝ, R t = (cre 0 : ℝ) + ∑ k : Fin 9,
      ((cre ⟨1 + k.val, by omega⟩ : ℝ) * (t ^ 1 * Real.exp (-zqLam k * t ^ 2)) +
       (cre ⟨10 + k.val, by omega⟩ : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) +
       (cre ⟨19 + k.val, by omega⟩ : ℝ) * (t ^ 5 * Real.exp (-zqLam k * t ^ 2))) := by
    intro t
    dsimp only [R]; unfold zqRadial; rw [Complex.re_sum]
    have hpt : ∀ i : Fin 28, (mkZqC cre cim i * (zqRadialIdx i t : ℂ)).re = (cre i : ℝ) * zqRadialIdx i t := fun i => by simp [mkZqC]
    simp_rw [hpt]; rw [sum_fin28_eq]; congr 1
    · simp [zqRadialIdx]
    · refine Finset.sum_congr rfl fun k _ => ?_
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
      simp only [zqRadialIdx, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
        hidx1, hidx2, hidx3, pow_one]
  have hI_eq : ∀ t : ℝ, I t = (cim 0 : ℝ) + ∑ k : Fin 9,
      ((cim ⟨1 + k.val, by omega⟩ : ℝ) * (t ^ 1 * Real.exp (-zqLam k * t ^ 2)) +
       (cim ⟨10 + k.val, by omega⟩ : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) +
       (cim ⟨19 + k.val, by omega⟩ : ℝ) * (t ^ 5 * Real.exp (-zqLam k * t ^ 2))) := by
    intro t
    dsimp only [I]; unfold zqRadial; rw [Complex.im_sum]
    have hpt : ∀ i : Fin 28, (mkZqC cre cim i * (zqRadialIdx i t : ℂ)).im = (cim i : ℝ) * zqRadialIdx i t := fun i => by simp [mkZqC]
    simp_rw [hpt]; rw [sum_fin28_eq]; congr 1
    · simp [zqRadialIdx]
    · refine Finset.sum_congr rfl fun k _ => ?_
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
      simp only [zqRadialIdx, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
        hidx1, hidx2, hidx3, pow_one]
  have hdR1 : ∀ t : ℝ, HasDerivAt R (R' t) t := by
    intro t
    have hsum : HasDerivAt (fun x => (cre 0 : ℝ) + ∑ k : Fin 9,
        ((cre ⟨1 + k.val, by omega⟩ : ℝ) * (x ^ 1 * Real.exp (-zqLam k * x ^ 2)) +
         (cre ⟨10 + k.val, by omega⟩ : ℝ) * (x ^ 3 * Real.exp (-zqLam k * x ^ 2)) +
         (cre ⟨19 + k.val, by omega⟩ : ℝ) * (x ^ 5 * Real.exp (-zqLam k * x ^ 2)))) (0 + R' t) t := by
      refine (hasDerivAt_const t _).add (HasDerivAt.fun_sum fun k _ => ?_)
      exact (((hasDerivAt_zqBasis0 (by omega) (zqLam k) t).const_mul _).add
        ((hasDerivAt_zqBasis0 (by omega) (zqLam k) t).const_mul _)).add
        ((hasDerivAt_zqBasis0 (by omega) (zqLam k) t).const_mul _)
    rw [zero_add] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hR_eq)
  have hdI1 : ∀ t : ℝ, HasDerivAt I (I' t) t := by
    intro t
    have hsum : HasDerivAt (fun x => (cim 0 : ℝ) + ∑ k : Fin 9,
        ((cim ⟨1 + k.val, by omega⟩ : ℝ) * (x ^ 1 * Real.exp (-zqLam k * x ^ 2)) +
         (cim ⟨10 + k.val, by omega⟩ : ℝ) * (x ^ 3 * Real.exp (-zqLam k * x ^ 2)) +
         (cim ⟨19 + k.val, by omega⟩ : ℝ) * (x ^ 5 * Real.exp (-zqLam k * x ^ 2)))) (0 + I' t) t := by
      refine (hasDerivAt_const t _).add (HasDerivAt.fun_sum fun k _ => ?_)
      exact (((hasDerivAt_zqBasis0 (by omega) (zqLam k) t).const_mul _).add
        ((hasDerivAt_zqBasis0 (by omega) (zqLam k) t).const_mul _)).add
        ((hasDerivAt_zqBasis0 (by omega) (zqLam k) t).const_mul _)
    rw [zero_add] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hI_eq)
  have hdR2 : ∀ t : ℝ, HasDerivAt R' (R'' t) t := fun t => HasDerivAt.fun_sum fun k _ =>
    (((hasDerivAt_zqBasis1 (Or.inl rfl) (zqLam k) t).const_mul _).add
      ((hasDerivAt_zqBasis1 (Or.inr (Or.inl rfl)) (zqLam k) t).const_mul _)).add
      ((hasDerivAt_zqBasis1 (Or.inr (Or.inr rfl)) (zqLam k) t).const_mul _)
  have hdI2 : ∀ t : ℝ, HasDerivAt I' (I'' t) t := fun t => HasDerivAt.fun_sum fun k _ =>
    (((hasDerivAt_zqBasis1 (Or.inl rfl) (zqLam k) t).const_mul _).add
      ((hasDerivAt_zqBasis1 (Or.inr (Or.inl rfl)) (zqLam k) t).const_mul _)).add
      ((hasDerivAt_zqBasis1 (Or.inr (Or.inr rfl)) (zqLam k) t).const_mul _)
  let N : ℝ → ℝ := fun t => R t ^ 2 + I t ^ 2
  let N' : ℝ → ℝ := fun t => 2 * (R t * R' t + I t * I' t)
  let N'' : ℝ → ℝ := fun t => 2 * (R' t ^ 2 + I' t ^ 2 + R t * R'' t + I t * I'' t)
  have hdN1 : ∀ t : ℝ, HasDerivAt N (N' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => R x ^ 2) (2 * R t ^ 1 * R' t) t := by
      simpa using (hdR1 t).fun_pow 2
    have h2 : HasDerivAt (fun x => I x ^ 2) (2 * I t ^ 1 * I' t) t := by
      simpa using (hdI1 t).fun_pow 2
    convert h1.fun_add h2 using 1; dsimp only [N']; ring
  have hdN2 : ∀ t : ℝ, HasDerivAt N' (N'' t) t := by
    intro t
    have h1 := (hdR1 t).fun_mul (hdR2 t)
    have h2 := (hdI1 t).fun_mul (hdI2 t)
    convert (h1.fun_add h2).const_mul 2 using 1; dsimp only [N'']; ring
  have hpt_hi : ∀ x : ℚ, 0 ≤ x →
      N (x : ℝ) * (dyScale : ℝ) ≤ (dyZqNormSqAt cRe cIm (dyOfRat x) (dyZqExpPtList (dyOfRat x)) : ℝ) := by
    intro x hx
    have hxR : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx
    have hxDy := dyOfRat_sound x
    have ⟨hre, him⟩ := dyZqRadialReImAt_sound cre cim cRe cIm hcRe_dy hcIm_dy hxR hxDy
      (fun k => dyZqExpPtList_sound hxR hxDy k)
    exact (dyAdd_sound (dySq_sound hre) (dySq_sound him)).2
  have hd2_sound : ∀ {a b : ℚ}, 0 ≤ a → a ≤ b → ∀ {t : ℝ}, (a : ℝ) ≤ t → t ≤ (b : ℝ) →
      let d2 := dyZqRadialD2With cRe cIm ((dyOfRat a).1, (dyOfRat b).2)
        (dyZipExpIvl (dyZqExpPtList (dyOfRat b)) (dyZqExpPtList (dyOfRat a)))
      dyContains d2.1.1 (R t) ∧ dyContains d2.1.2 (I t) ∧
      dyContains d2.2.1 (R'' t) ∧ dyContains d2.2.2 (I'' t) := by
    intro a b ha0 hab t hta htb
    have ha0R : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha0
    have habR : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr hab
    have ht0 : 0 ≤ t := ha0R.trans hta
    have hS := dyScale_posR
    let t1 := ((dyOfRat a).1, (dyOfRat b).2)
    let eList := dyZipExpIvl (dyZqExpPtList (dyOfRat b)) (dyZqExpPtList (dyOfRat a))
    have ht1 : dyContains t1 t := by
      unfold dyContains; exact ⟨(dyOfRat_sound a).1.trans (mul_le_mul_of_nonneg_right hta hS.le),
        (mul_le_mul_of_nonneg_right htb hS.le).trans (dyOfRat_sound b).2⟩
    have ht2 : dyContains (dySqNonneg t1) (t ^ 2) := dySqNonneg_sound ht0 ht1
    have ht3 : dyContains (dyMul t1 (dySqNonneg t1)) (t ^ 3) := by
      simpa [pow_succ, pow_two, mul_assoc] using dyMul_sound ht1 ht2
    have ht5 : dyContains (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) (t ^ 5) := by
      have h := dyMul_sound ht3 ht2
      have heq : t ^ 3 * t ^ 2 = t ^ 5 := by ring
      rwa [heq] at h
    have ht7 : dyContains (dyMul (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) (dySqNonneg t1)) (t ^ 7) := by
      have h := dyMul_sound ht5 ht2
      have heq : t ^ 5 * t ^ 2 = t ^ 7 := by ring
      rwa [heq] at h
    let step : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) → Fin 9 →
        ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) := fun acc k =>
      let lam := dyZqLamLit k
      let lam2 := dyZq4Lam2Lit k
      let uk := eList.getD k.val (0, 0)
      let b1 := dyMul t1 uk
      let b3 := dyMul (dyMul t1 (dySqNonneg t1)) uk
      let b5 := dyMul (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) uk
      let b7 := dyMul (dyMul (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) (dySqNonneg t1)) uk
      let d2_1 := dySub (dyMul lam2 b3) (dyScaleInt 6 (dyMul lam b1))
      let d2_3 := dyAdd (dySub (dyScaleInt 6 b1) (dyScaleInt 14 (dyMul lam b3))) (dyMul lam2 b5)
      let d2_5 := dyAdd (dySub (dyScaleInt 20 b3) (dyScaleInt 22 (dyMul lam b5))) (dyMul lam2 b7)
      let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
      let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
      let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
      ((dyAdd acc.1.1 (dyAdd (dyMul (cRe i1) b1) (dyAdd (dyMul (cRe i2) b3) (dyMul (cRe i3) b5))),
        dyAdd acc.1.2 (dyAdd (dyMul (cIm i1) b1) (dyAdd (dyMul (cIm i2) b3) (dyMul (cIm i3) b5)))),
       (dyAdd acc.2.1 (dyAdd (dyMul (cRe i1) d2_1) (dyAdd (dyMul (cRe i2) d2_3) (dyMul (cRe i3) d2_5))),
        dyAdd acc.2.2 (dyAdd (dyMul (cIm i1) d2_1) (dyAdd (dyMul (cIm i2) d2_3) (dyMul (cIm i3) d2_5)))))
    let tr0 : Fin 9 → ℝ := fun k =>
      (cre ⟨1 + k.val, by omega⟩ : ℝ) * (t * Real.exp (-zqLam k * t ^ 2)) +
      ((cre ⟨10 + k.val, by omega⟩ : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) +
       (cre ⟨19 + k.val, by omega⟩ : ℝ) * (t ^ 5 * Real.exp (-zqLam k * t ^ 2)))
    let ti0 : Fin 9 → ℝ := fun k =>
      (cim ⟨1 + k.val, by omega⟩ : ℝ) * (t * Real.exp (-zqLam k * t ^ 2)) +
      ((cim ⟨10 + k.val, by omega⟩ : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) +
       (cim ⟨19 + k.val, by omega⟩ : ℝ) * (t ^ 5 * Real.exp (-zqLam k * t ^ 2)))
    let tr2 : Fin 9 → ℝ := fun k =>
      (cre ⟨1 + k.val, by omega⟩ : ℝ) * zqBasisD2 1 (zqLam k) t +
      ((cre ⟨10 + k.val, by omega⟩ : ℝ) * zqBasisD2 3 (zqLam k) t +
       (cre ⟨19 + k.val, by omega⟩ : ℝ) * zqBasisD2 5 (zqLam k) t)
    let ti2 : Fin 9 → ℝ := fun k =>
      (cim ⟨1 + k.val, by omega⟩ : ℝ) * zqBasisD2 1 (zqLam k) t +
      ((cim ⟨10 + k.val, by omega⟩ : ℝ) * zqBasisD2 3 (zqLam k) t +
       (cim ⟨19 + k.val, by omega⟩ : ℝ) * zqBasisD2 5 (zqLam k) t)
    have hfold : ∀ (l : List (Fin 9)) (acc : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)))
        (r0v i0v r2v i2v : ℝ),
        dyContains acc.1.1 r0v → dyContains acc.1.2 i0v →
        dyContains acc.2.1 r2v → dyContains acc.2.2 i2v →
        dyContains (l.foldl step acc).1.1 (r0v + (l.map tr0).sum) ∧
        dyContains (l.foldl step acc).1.2 (i0v + (l.map ti0).sum) ∧
        dyContains (l.foldl step acc).2.1 (r2v + (l.map tr2).sum) ∧
        dyContains (l.foldl step acc).2.2 (i2v + (l.map ti2).sum) := by
      intro l
      induction l with
      | nil => intro acc r0v i0v r2v i2v h1 h2 h3 h4; simpa using ⟨h1, h2, h3, h4⟩
      | cons k tl ih =>
        intro acc r0v i0v r2v i2v h1 h2 h3 h4
        have hlam := dyZqLamLit_sound k
        have hlam2 := dyZq4Lam2Lit_sound k
        let uk := eList.getD k.val (0, 0)
        let b1 := dyMul t1 uk
        let b3 := dyMul (dyMul t1 (dySqNonneg t1)) uk
        let b5 := dyMul (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) uk
        let b7 := dyMul (dyMul (dyMul (dyMul t1 (dySqNonneg t1)) (dySqNonneg t1)) (dySqNonneg t1)) uk
        have huk : dyContains uk (Real.exp (-zqLam k * t ^ 2)) :=
          dyZipExpIvl_sound ha0R habR (dyOfRat_sound a) (dyOfRat_sound b) ⟨hta, htb⟩ k
        have hb1 : dyContains b1 (t * Real.exp (-zqLam k * t ^ 2)) := dyMul_sound ht1 huk
        have hb3 : dyContains b3 (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) := dyMul_sound ht3 huk
        have hb5 : dyContains b5 (t ^ 5 * Real.exp (-zqLam k * t ^ 2)) := dyMul_sound ht5 huk
        have hb7 : dyContains b7 (t ^ 7 * Real.exp (-zqLam k * t ^ 2)) := dyMul_sound ht7 huk
        have hd2_1 : dyContains (dySub (dyMul (dyZq4Lam2Lit k) b3) (dyScaleInt 6 (dyMul (dyZqLamLit k) b1)))
            (zqBasisD2 1 (zqLam k) t) := by
          have h := dySub_sound (dyMul_sound hlam2 hb3) (dyScaleInt_sound 6 (dyMul_sound hlam hb1))
          have heq : 4 * zqLam k ^ 2 * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) -
              (6 : ℝ) * (zqLam k * (t * Real.exp (-zqLam k * t ^ 2))) = zqBasisD2 1 (zqLam k) t := by
            unfold zqBasisD2; norm_num; ring
          simpa only [Int.cast_ofNat, heq] using h
        have hd2_3 : dyContains (dyAdd (dySub (dyScaleInt 6 b1) (dyScaleInt 14 (dyMul (dyZqLamLit k) b3)))
            (dyMul (dyZq4Lam2Lit k) b5)) (zqBasisD2 3 (zqLam k) t) := by
          have h := dyAdd_sound (dySub_sound (dyScaleInt_sound 6 hb1) (dyScaleInt_sound 14 (dyMul_sound hlam hb3)))
            (dyMul_sound hlam2 hb5)
          have heq : (6 : ℝ) * (t * Real.exp (-zqLam k * t ^ 2)) -
              (14 : ℝ) * (zqLam k * (t ^ 3 * Real.exp (-zqLam k * t ^ 2))) +
              4 * zqLam k ^ 2 * (t ^ 5 * Real.exp (-zqLam k * t ^ 2)) = zqBasisD2 3 (zqLam k) t := by
            unfold zqBasisD2; norm_num; ring
          simpa only [Int.cast_ofNat, heq] using h
        have hd2_5 : dyContains (dyAdd (dySub (dyScaleInt 20 b3) (dyScaleInt 22 (dyMul (dyZqLamLit k) b5)))
            (dyMul (dyZq4Lam2Lit k) b7)) (zqBasisD2 5 (zqLam k) t) := by
          have h := dyAdd_sound (dySub_sound (dyScaleInt_sound 20 hb3) (dyScaleInt_sound 22 (dyMul_sound hlam hb5)))
            (dyMul_sound hlam2 hb7)
          have heq : (20 : ℝ) * (t ^ 3 * Real.exp (-zqLam k * t ^ 2)) -
              (22 : ℝ) * (zqLam k * (t ^ 5 * Real.exp (-zqLam k * t ^ 2))) +
              4 * zqLam k ^ 2 * (t ^ 7 * Real.exp (-zqLam k * t ^ 2)) = zqBasisD2 5 (zqLam k) t := by
            unfold zqBasisD2; norm_num; ring
          simpa only [Int.cast_ofNat, heq] using h
        have hr0' : dyContains (step acc k).1.1 (r0v + tr0 k) :=
          dyAdd_sound h1 (dyAdd_sound (dyMul_sound (hcRe_dy _) hb1)
            (dyAdd_sound (dyMul_sound (hcRe_dy _) hb3) (dyMul_sound (hcRe_dy _) hb5)))
        have hi0' : dyContains (step acc k).1.2 (i0v + ti0 k) :=
          dyAdd_sound h2 (dyAdd_sound (dyMul_sound (hcIm_dy _) hb1)
            (dyAdd_sound (dyMul_sound (hcIm_dy _) hb3) (dyMul_sound (hcIm_dy _) hb5)))
        have hr2' : dyContains (step acc k).2.1 (r2v + tr2 k) :=
          dyAdd_sound h3 (dyAdd_sound (dyMul_sound (hcRe_dy _) hd2_1)
            (dyAdd_sound (dyMul_sound (hcRe_dy _) hd2_3) (dyMul_sound (hcRe_dy _) hd2_5)))
        have hi2' : dyContains (step acc k).2.2 (i2v + ti2 k) :=
          dyAdd_sound h4 (dyAdd_sound (dyMul_sound (hcIm_dy _) hd2_1)
            (dyAdd_sound (dyMul_sound (hcIm_dy _) hd2_3) (dyMul_sound (hcIm_dy _) hd2_5)))
        simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using
          ih (step acc k) (r0v + tr0 k) (i0v + ti0 k) (r2v + tr2 k) (i2v + ti2 k) hr0' hi0' hr2' hi2'
    have hmain := hfold (List.finRange 9) ((cRe 0, cIm 0), ((0, 0), (0, 0)))
      (cre 0 : ℝ) (cim 0 : ℝ) 0 0 (hcRe_dy 0) (hcIm_dy 0) dyContains_zero dyContains_zero
    have heq_r0 : (cre 0 : ℝ) + ((List.finRange 9).map tr0).sum = R t := by
      rw [hR_eq, show ((List.finRange 9).map tr0).sum = ∑ k : Fin 9, tr0 k from by rw [Fin.sum_univ_def]]
      congr 1; refine Finset.sum_congr rfl fun k _ => by dsimp only [tr0]; ring
    have heq_i0 : (cim 0 : ℝ) + ((List.finRange 9).map ti0).sum = I t := by
      rw [hI_eq, show ((List.finRange 9).map ti0).sum = ∑ k : Fin 9, ti0 k from by rw [Fin.sum_univ_def]]
      congr 1; refine Finset.sum_congr rfl fun k _ => by dsimp only [ti0]; ring
    have heq_r2 : 0 + ((List.finRange 9).map tr2).sum = R'' t := by
      rw [zero_add, show ((List.finRange 9).map tr2).sum = ∑ k : Fin 9, tr2 k from by rw [Fin.sum_univ_def]]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [tr2]; ring
    have heq_i2 : 0 + ((List.finRange 9).map ti2).sum = I'' t := by
      rw [zero_add, show ((List.finRange 9).map ti2).sum = ∑ k : Fin 9, ti2 k from by rw [Fin.sum_univ_def]]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [ti2]; ring
    rw [heq_r0, heq_i0, heq_r2, heq_i2] at hmain
    exact hmain
  suffices hgen : ∀ (g : List ℚ) (cur : ℚ) (nCurHi : ℤ), 0 ≤ cur →
      N (cur : ℝ) * (dyScale : ℝ) ≤ (nCurHi : ℝ) →
      checkDyZqChordGridAux cRe cIm tEnd cur (dyOfRat cur) (dyZqExpPtList (dyOfRat cur)) nCurHi g = true →
      ∀ t : ℝ, (cur : ℝ) ≤ t → t < (tEnd : ℝ) → ‖zqRadial (mkZqC cre cim) t‖ ≤ 1 from
    hgen grid tStart (dyZqNormSqAt cRe cIm (dyOfRat tStart) (dyZqExpPtList (dyOfRat tStart)))
      htStart (hpt_hi tStart htStart) hok
  intro g
  induction g with
  | nil =>
    intro cur nCurHi _ _ hok t hlo hhi
    simp only [checkDyZqChordGridAux, decide_eq_true_eq] at hok
    have hEnd : (tEnd : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hok
    linarith
  | cons b tl ih =>
    intro cur nCurHi hcur hnCur hok t hlo hhi
    simp only [checkDyZqChordGridAux, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hcb, hbd_bool⟩, hrest⟩
    have hbd := intLe_true_le hbd_bool
    have hb0 : 0 ≤ b := hcur.trans hcb
    by_cases htb : t ≤ (b : ℝ)
    · let d2 := dyZqRadialD2With cRe cIm ((dyOfRat cur).1, (dyOfRat b).2)
        (dyZipExpIvl (dyZqExpPtList (dyOfRat b)) (dyZqExpPtList (dyOfRat cur)))
      let n2Lo : ℤ := 2 * (dyAdd (dyMul d2.1.1 d2.2.1) (dyMul d2.1.2 d2.2.2)).1
      let K : ℤ := intMax 0 (-n2Lo)
      let h2 : ℤ := (dyDivPosInt 8 (dySqNonneg (dySub (dyOfRat b) (dyOfRat cur)))).2
      have hK_nn_Z : (0 : ℤ) ≤ K := left_le_intMax_cv 0 (-n2Lo)
      have hK_ge_Z : -n2Lo ≤ K := right_le_intMax_cv 0 (-n2Lo)
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) / (dyScale : ℝ) :=
        div_nonneg (by exact_mod_cast hK_nn_Z) dyScale_posR.le
      have hN2_ge : ∀ x ∈ Set.Icc (cur : ℝ) (b : ℝ), -((K : ℝ) / (dyScale : ℝ)) ≤ N'' x := by
        intro x hx
        have ⟨h1, h2', h3, h4⟩ := hd2_sound hcur hcb hx.1 hx.2
        have hsum := dyAdd_sound (dyMul_sound h1 h3) (dyMul_sound h2' h4)
        have h2mul : (n2Lo : ℝ) ≤ (2 * (R x * R'' x + I x * I'' x)) * (dyScale : ℝ) := by
          have : (2 : ℝ) * ((dyAdd (dyMul d2.1.1 d2.2.1) (dyMul d2.1.2 d2.2.2)).1 : ℝ) ≤
              2 * ((R x * R'' x + I x * I'' x) * (dyScale : ℝ)) := by linarith [hsum.1]
          simpa [n2Lo] using (by linarith : (2 : ℝ) * ((dyAdd (dyMul d2.1.1 d2.2.1) (dyMul d2.1.2 d2.2.2)).1 : ℝ) ≤ _)
        have hK_ge : -(K : ℝ) ≤ (n2Lo : ℝ) := by
          have : (-n2Lo : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_Z
          linarith
        have hN2_ge_prod : 2 * (R x * R'' x + I x * I'' x) ≤ N'' x := by
          dsimp only [N'']; nlinarith [sq_nonneg (R' x), sq_nonneg (I' x)]
        have hdiv : -((K : ℝ) / (dyScale : ℝ)) ≤ 2 * (R x * R'' x + I x * I'' x) := by
          rw [← neg_div, div_le_iff₀ dyScale_posR]; linarith
        linarith
      have hchord := chord_convexity_bound (Rat.cast_le.mpr hcb) hK_nn
        (fun x _ => hdN1 x) (fun x _ => hdN2 x) hN2_ge t ⟨hlo, htb⟩
      have hS := dyScale_posR
      have hNb := hpt_hi b hb0
      let nbHi := dyZqNormSqAt cRe cIm (dyOfRat b) (dyZqExpPtList (dyOfRat b))
      have hmax_ge1 : nCurHi ≤ intMax nCurHi nbHi := left_le_intMax_cv nCurHi nbHi
      have hmax_ge2 : nbHi ≤ intMax nCurHi nbHi := right_le_intMax_cv nCurHi nbHi
      have hmax_le : max (N (cur : ℝ)) (N (b : ℝ)) * (dyScale : ℝ) ≤ (intMax nCurHi nbHi : ℝ) := by
        rw [max_mul_of_nonneg _ _ hS.le]
        have h1 : (nCurHi : ℝ) ≤ (intMax nCurHi nbHi : ℝ) := by exact_mod_cast hmax_ge1
        have h2' : (nbHi : ℝ) ≤ (intMax nCurHi nbHi : ℝ) := by exact_mod_cast hmax_ge2
        exact max_le (hnCur.trans h1) (hNb.trans h2')
      have hh2_le : (((b : ℝ) - (cur : ℝ)) ^ 2 / 8) * (dyScale : ℝ) ≤ (h2 : ℝ) := by
        have hsub : dyContains (dySub (dyOfRat b) (dyOfRat cur)) ((b : ℝ) - (cur : ℝ)) :=
          dySub_sound (dyOfRat_sound b) (dyOfRat_sound cur)
        have hsq := dySqNonneg_sound (sub_nonneg.mpr (Rat.cast_le.mpr hcb)) hsub
        have hdiv := (dyDivPosInt_sound (by omega : (0 : ℤ) < 8) hsq).2
        simpa only [h2, Int.cast_ofNat] using hdiv
      have hcorr_le : (((K : ℝ) / (dyScale : ℝ)) / 8 * ((b : ℝ) - (cur : ℝ)) ^ 2) * (dyScale : ℝ) ≤
          (dyHi (K * h2) : ℝ) := by
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_nn_Z
        have hdh := le_dyHi_mulR (K * h2)
        push_cast at hdh
        have h1 : (K : ℝ) * ((((b : ℝ) - (cur : ℝ)) ^ 2 / 8) * (dyScale : ℝ)) ≤ (K : ℝ) * (h2 : ℝ) :=
          mul_le_mul_of_nonneg_left hh2_le hK0
        have heq : (((K : ℝ) / (dyScale : ℝ)) / 8 * ((b : ℝ) - (cur : ℝ)) ^ 2) * (dyScale : ℝ) * (dyScale : ℝ) =
            (K : ℝ) * ((((b : ℝ) - (cur : ℝ)) ^ 2 / 8) * (dyScale : ℝ)) := by
          field_simp [hS.ne']
        exact le_of_mul_le_mul_right (by linarith) hS
      have hNt_S : N t * (dyScale : ℝ) ≤ (dyScale : ℝ) := by
        have hbdR : (intMax nCurHi nbHi : ℝ) + (dyHi (K * h2) : ℝ) ≤ (dyScale : ℝ) := by
          exact_mod_cast hbd
        have hchS := mul_le_mul_of_nonneg_right hchord hS.le
        linarith
      have hNt1 : N t ≤ 1 := le_of_mul_le_mul_right (by linarith) hS
      have hnorm_sq : ‖zqRadial (mkZqC cre cim) t‖ ^ 2 = N t := by
        dsimp only [N, R, I]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      nlinarith [norm_nonneg (zqRadial (mkZqC cre cim) t)]
    · push Not at htb
      exact ih b (dyZqNormSqAt cRe cIm (dyOfRat b) (dyZqExpPtList (dyOfRat b))) hb0 (hpt_hi b hb0) hrest t htb.le hhi

def dyZqTail24Step (cN : Fin 28 → ℚ) (acc : ℤ × ℤ) (k : Fin 9) : ℤ × ℤ :=
  let lam : ℚ := (2 : ℚ) ^ k.val / 16
  let inv64 := dyPow64 (dyOfRat (1 / (1 + 9 * lam)))
  let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
  let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
  let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
  let lin := dyOfRat (cN i1 * 24 + cN i2 * 24 ^ 3 + cN i3 * 24 ^ 5)
  dyAdd acc (dyMul lin inv64)

def checkDyZqTail24 (cre cim cN : Fin 28 → ℚ) : Bool :=
  let hNorms := (List.finRange 28).all fun i =>
    decide (0 ≤ cN i) && decide (cre i * cre i + cim i * cim i ≤ cN i * cN i)
  let tailSum : ℤ × ℤ := (List.finRange 9).foldl (dyZqTail24Step cN) (dyOfRat (cN 0))
  hNorms && decide (tailSum.2 ≤ dyScale)

theorem checkDyZqTail24_sound (cre cim cN : Fin 28 → ℚ)
    (hok : checkDyZqTail24 cre cim cN = true) :
    (∀ i : Fin 28, 0 ≤ cN i ∧ ‖mkZqC cre cim i‖ ≤ (cN i : ℝ)) ∧
    (∀ t : ℝ, 24 ≤ t → ‖zqRadial (mkZqC cre cim) t‖ ≤ 1) := by
  simp only [checkDyZqTail24, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hnorms, hsum_le⟩
  have hcN : ∀ i : Fin 28, 0 ≤ cN i ∧ ‖mkZqC cre cim i‖ ≤ (cN i : ℝ) := by
    intro i
    have hi := hnorms i (List.mem_finRange i)
    refine ⟨hi.1, ?_⟩
    have hsq : ‖mkZqC cre cim i‖ ^ 2 = (cre i : ℝ) ^ 2 + (cim i : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [mkZqC, sq]
    have hle : (cre i : ℝ) ^ 2 + (cim i : ℝ) ^ 2 ≤ (cN i : ℝ) ^ 2 := by
      have : (cre i : ℝ) * (cre i : ℝ) + (cim i : ℝ) * (cim i : ℝ) ≤ (cN i : ℝ) * (cN i : ℝ) := by
        exact_mod_cast hi.2
      linarith
    have hcN_nn : (0 : ℝ) ≤ (cN i : ℝ) := Rat.cast_nonneg.mpr hi.1
    nlinarith [norm_nonneg (mkZqC cre cim i)]
  refine ⟨hcN, fun t ht24 => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  let rTerm : Fin 9 → ℝ := fun k =>
    ((cN ⟨1 + k.val, by omega⟩ : ℝ) * 24 + (cN ⟨10 + k.val, by omega⟩ : ℝ) * 24 ^ 3 +
      (cN ⟨19 + k.val, by omega⟩ : ℝ) * 24 ^ 5) * (1 + 9 * zqLam k)⁻¹ ^ 64
  have hfold : ∀ (l : List (Fin 9)) (acc : ℤ × ℤ) (v : ℝ),
      dyContains acc v → dyContains (l.foldl (dyZqTail24Step cN) acc) (v + (l.map rTerm).sum) := by
    intro l
    induction l with
    | nil => intro acc v hv; simpa using hv
    | cons k tl ih =>
      intro acc v hv
      have hlam0 := zqLam_pos k
      have hinv : dyContains (dyPow64 (dyOfRat (1 / (1 + 9 * ((2 : ℚ) ^ k.val / 16)))))
          ((1 + 9 * zqLam k)⁻¹ ^ 64) := by
        have h1 : dyContains (dyOfRat (1 / (1 + 9 * ((2 : ℚ) ^ k.val / 16)))) ((1 + 9 * zqLam k)⁻¹) := by
          have h := dyOfRat_sound (1 / (1 + 9 * ((2 : ℚ) ^ k.val / 16)))
          have heq : ((1 / (1 + 9 * ((2 : ℚ) ^ k.val / 16)) : ℚ) : ℝ) = (1 + 9 * zqLam k)⁻¹ := by
            unfold zqLam; push_cast; rw [one_div]
          rwa [heq] at h
        exact dyPow64_sound (by positivity) h1
      have hlin : dyContains (dyOfRat (cN ⟨1 + k.val, by omega⟩ * 24 + cN ⟨10 + k.val, by omega⟩ * 24 ^ 3 +
          cN ⟨19 + k.val, by omega⟩ * 24 ^ 5))
          ((cN ⟨1 + k.val, by omega⟩ : ℝ) * 24 + (cN ⟨10 + k.val, by omega⟩ : ℝ) * 24 ^ 3 +
            (cN ⟨19 + k.val, by omega⟩ : ℝ) * 24 ^ 5) := by
        have h := dyOfRat_sound (cN ⟨1 + k.val, by omega⟩ * 24 + cN ⟨10 + k.val, by omega⟩ * 24 ^ 3 +
          cN ⟨19 + k.val, by omega⟩ * 24 ^ 5)
        push_cast at h; exact h
      have hnext : dyContains (dyZqTail24Step cN acc k) (v + rTerm k) := dyAdd_sound hv (dyMul_sound hlin hinv)
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
      exact ih (dyZqTail24Step cN acc k) (v + rTerm k) hnext
  have hmain := hfold (List.finRange 9) (dyOfRat (cN 0)) (cN 0 : ℝ) (dyOfRat_sound (cN 0))
  have hsum_leR : (cN 0 : ℝ) + ∑ k : Fin 9, rTerm k ≤ 1 := by
    have hsum9 : ((List.finRange 9).map rTerm).sum = ∑ k : Fin 9, rTerm k := by rw [Fin.sum_univ_def]
    rw [hsum9] at hmain
    have hsum_leR' : (((List.finRange 9).foldl (dyZqTail24Step cN) (dyOfRat (cN 0))).2 : ℝ) ≤ (dyScale : ℝ) :=
      Int.cast_le.mpr hsum_le
    have hleS : ((cN 0 : ℝ) + ∑ k : Fin 9, rTerm k) * (dyScale : ℝ) ≤ (dyScale : ℝ) :=
      hmain.2.trans hsum_leR'
    exact le_of_mul_le_mul_right (by linarith) dyScale_posR
  calc ‖zqRadial (mkZqC cre cim) t‖
      ≤ ∑ i : Fin 28, ‖mkZqC cre cim i * (zqRadialIdx i t : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 28, ‖mkZqC cre cim i‖ * |zqRadialIdx i t| := by
        refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖mkZqC cre cim 0‖ * |zqRadialIdx 0 t| +
        ∑ k : Fin 9,
          (‖mkZqC cre cim ⟨1 + k.val, by omega⟩‖ * |zqRadialIdx ⟨1 + k.val, by omega⟩ t| +
           ‖mkZqC cre cim ⟨10 + k.val, by omega⟩‖ * |zqRadialIdx ⟨10 + k.val, by omega⟩ t| +
           ‖mkZqC cre cim ⟨19 + k.val, by omega⟩‖ * |zqRadialIdx ⟨19 + k.val, by omega⟩ t|) := sum_fin28_eq _
    _ ≤ (cN 0 : ℝ) + ∑ k : Fin 9, rTerm k := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
        · simp only [zqRadialIdx, Fin.val_zero, ↓reduceIte, abs_one, mul_one]; exact (hcN 0).2
        · have hlam : (1 / 16 : ℝ) ≤ zqLam k := by
            unfold zqLam
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k.val := one_le_pow₀ (by norm_num)
            linarith
          have hb1 := pow_mul_exp_neg_le_24 1 (by omega) hlam ht24
          have hb3 := pow_mul_exp_neg_le_24 3 (by omega) hlam ht24
          have hb5 := pow_mul_exp_neg_le_24 5 (by omega) hlam ht24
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
          simp only [zqRadialIdx, rTerm, hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte,
            hidx1, hidx2, hidx3]
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          have h1 := mul_le_mul (hcN ⟨1 + k.val, by omega⟩).2 (by simpa only [pow_one] using hb1) (by positivity) (Rat.cast_nonneg.mpr (hcN _).1)
          have h3 := mul_le_mul (hcN ⟨10 + k.val, by omega⟩).2 hb3 (by positivity) (Rat.cast_nonneg.mpr (hcN _).1)
          have h5 := mul_le_mul (hcN ⟨19 + k.val, by omega⟩).2 hb5 (by positivity) (Rat.cast_nonneg.mpr (hcN _).1)
          linarith
    _ ≤ 1 := hsum_leR

theorem checkDyZqDisk_sound (cre cim cN : Fin 28 → ℚ) (cRe cIm : Fin 28 → ℤ × ℤ)
    (hcRe : ∀ i, cRe i = dyOfRat (cre i)) (hcIm : ∀ i, cIm i = dyOfRat (cim i))
    (tSplit : ℚ) (hSplit0 : 0 ≤ tSplit) (grid1 grid2 : List ℚ)
    (hgrid1 : checkDyZqChordGridRange cRe cIm 0 tSplit grid1 = true)
    (hgrid2 : checkDyZqChordGridRange cRe cIm tSplit 24 grid2 = true)
    (htail : checkDyZqTail24 cre cim cN = true) :
    ∀ t : ℝ, 0 ≤ t → ‖zqRadial (mkZqC cre cim) t‖ ≤ 1 := by
  intro t ht0
  by_cases htS : t < (tSplit : ℝ)
  · exact checkDyZqChordGridRange_sound cre cim cRe cIm hcRe hcIm 0 tSplit le_rfl grid1 hgrid1 t (by simpa using ht0) htS
  · push Not at htS
    by_cases ht24 : t < 24
    · exact checkDyZqChordGridRange_sound cre cim cRe cIm hcRe hcIm tSplit 24 hSplit0 grid2 hgrid2 t htS (by simpa using ht24)
    · push Not at ht24
      exact (checkDyZqTail24_sound cre cim cN htail).2 t ht24


def dyZqExpBound361Step (cN : Fin 28 → ℚ) (acc : ℤ × ℤ) (k : Fin 9) : ℤ × ℤ :=
  let lam : ℚ := (2 : ℚ) ^ k.val / 16
  let rDy := dyOfRat (lam / (1 + lam))
  let r359 := dyPow rDy 359
  let r360 := dyMul r359 rDy
  let r361 := dyMul r360 rDy
  let i12 := dyOfRat ((1 / (1 + lam)) ^ 2)
  let i14 := dyOfRat ((1 / (1 + lam)) ^ 4)
  let i16 := dyOfRat ((1 / (1 + lam)) ^ 6)
  let t0 := dyMul (dyOfRat (cN ⟨1 + k.val, by omega⟩)) (dyMul r361 i12)
  let t1 := dyScaleInt 361 (dyMul (dyOfRat (cN ⟨10 + k.val, by omega⟩)) (dyMul r360 i14))
  let t2 := dyScaleInt 130321 (dyMul (dyOfRat (cN ⟨19 + k.val, by omega⟩)) (dyMul r359 i16))
  dyAdd acc (dyAdd t0 (dyAdd t1 t2))

def dyZqExpBound361 (cN : Fin 28 → ℚ) : ℤ × ℤ :=
  (List.finRange 9).foldl (dyZqExpBound361Step cN) (0, 0)

def dyZqTailBound361Q (cfN cgN : Fin 28 → ℚ) : ℚ :=
  let ef := dyZqExpBound361 cfN
  let eg := dyZqExpBound361 cgN
  let tot := dyScaleInt 25
    (dyAdd (dyAdd (dyMul (dyOfRat (cfN 0)) eg) (dyMul (dyOfRat (cgN 0)) ef))
      (dyScaleInt 362 (dyMul ef eg)))
  (max 0 tot.2 : ℚ) / (dyScale : ℚ)

lemma dyZqTailBound361Q_nonneg (cfN cgN : Fin 28 → ℚ) : 0 ≤ dyZqTailBound361Q cfN cgN := by
  unfold dyZqTailBound361Q
  have hS : (0 : ℚ) < (dyScale : ℚ) := by exact_mod_cast dyScale_pos
  exact div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) _) hS.le

lemma succ_mul_psiConst_le_one (n : ℕ) : ((n + 1 : ℕ) : ℝ) * psiConst n ≤ 1 := by
  have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * psiConst n := by
    unfold psiConst; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr (psiConstRat_nonneg n)))
  have hsq : (((n + 1 : ℕ) : ℝ) * psiConst n) ^ 2 ≤ 1 := by
    have heq : (((n + 1 : ℕ) : ℝ) * psiConst n) ^ 2 = ((n + 1 : ℕ) : ℝ) * haagerupAlpha n := by
      rw [haagerupAlpha_eq]; ring
    rw [heq, haagerupAlpha]
    have hrat : (haagerupAlphaRat n : ℝ) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      have h := Rat.cast_le (K := ℝ).mpr (haagerupAlphaRat_le n)
      push_cast at h ⊢
      exact h
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : Real.pi * (haagerupAlphaRat n : ℝ) ≤ 4 * (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) :=
      mul_le_mul hpi4 hrat (Rat.cast_nonneg.mpr (by unfold haagerupAlphaRat; positivity)) (by norm_num)
    have h2 : ((n + 1 : ℕ) : ℝ) * (Real.pi * (haagerupAlphaRat n : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (4 * (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left h1 hpos1.le
    have h3 : ((n + 1 : ℕ) : ℝ) * (4 * (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)))) =
        2 / ((n + 2 : ℕ) : ℝ) := by
      field_simp [hpos1.ne']; ring
    have h4 : 2 / ((n + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hpos2
    linarith
  nlinarith

theorem zeroQuad_tail_361 (cf cg : Fin 28 → ℂ) (cfN cgN : Fin 28 → ℚ)
    (hcf0 : ∀ i : Fin 28, 0 ≤ cfN i ∧ ‖cf i‖ ≤ (cfN i : ℝ))
    (hcg0 : ∀ i : Fin 28, 0 ≤ cgN i ∧ ‖cg i‖ ≤ (cgN i : ℝ))
    (horth : (cf 0 * star (cg 0)).re = 0) :
    Summable (fun m : ℕ => |zqSeriesCoeff cf cg (361 + m)|) ∧
    (∑' m : ℕ, |zqSeriesCoeff cf cg (361 + m)|) ≤ (dyZqTailBound361Q cfN cgN : ℝ) := by
  let E : (Fin 28 → ℚ) → ℕ → ℝ := fun cN n =>
    ∑ k : Fin 9,
      let lam : ℝ := zqLam k
      let r : ℝ := lam / (1 + lam)
      let i1 : ℝ := 1 / (1 + lam)
      (cN ⟨1 + k.val, by omega⟩ : ℝ) * r ^ n * i1 ^ 2 +
      (cN ⟨10 + k.val, by omega⟩ : ℝ) * (n : ℝ) * r ^ (n - 1) * i1 ^ 4 +
      (cN ⟨19 + k.val, by omega⟩ : ℝ) * (n : ℝ) ^ 2 * r ^ (n - 2) * i1 ^ 6
  have hE_nn : ∀ (cN : Fin 28 → ℚ), (∀ i, 0 ≤ cN i) → ∀ n : ℕ, 0 ≤ E cN n := by
    intro cN hcN n
    refine Finset.sum_nonneg fun k _ => ?_
    have hlam := zqLam_pos k
    have hc1 : (0 : ℝ) ≤ (cN ⟨1 + k.val, by omega⟩ : ℝ) := Rat.cast_nonneg.mpr (hcN _)
    have hc2 : (0 : ℝ) ≤ (cN ⟨10 + k.val, by omega⟩ : ℝ) := Rat.cast_nonneg.mpr (hcN _)
    have hc3 : (0 : ℝ) ≤ (cN ⟨19 + k.val, by omega⟩ : ℝ) := Rat.cast_nonneg.mpr (hcN _)
    positivity
  have hE_dy361 : ∀ cN : Fin 28 → ℚ, dyContains (dyZqExpBound361 cN) (E cN 361) := by
    intro cN
    let rTerm : Fin 9 → ℝ := fun k =>
      let r : ℝ := zqLam k / (1 + zqLam k)
      let i1 : ℝ := 1 / (1 + zqLam k)
      (cN ⟨1 + k.val, by omega⟩ : ℝ) * (r ^ 361 * i1 ^ 2) +
      ((361 : ℝ) * ((cN ⟨10 + k.val, by omega⟩ : ℝ) * (r ^ 360 * i1 ^ 4)) +
       (130321 : ℝ) * ((cN ⟨19 + k.val, by omega⟩ : ℝ) * (r ^ 359 * i1 ^ 6)))
    have hfold : ∀ (l : List (Fin 9)) (acc : ℤ × ℤ) (v : ℝ),
        dyContains acc v → dyContains (l.foldl (dyZqExpBound361Step cN) acc) (v + (l.map rTerm).sum) := by
      intro l
      induction l with
      | nil => intro acc v hv; simpa using hv
      | cons k tl ih =>
        intro acc v hv
        let lamQ : ℚ := (2 : ℚ) ^ k.val / 16
        have hrDy : dyContains (dyOfRat (lamQ / (1 + lamQ))) (zqLam k / (1 + zqLam k)) := by
          have h := dyOfRat_sound (lamQ / (1 + lamQ))
          have heq : ((lamQ / (1 + lamQ) : ℚ) : ℝ) = zqLam k / (1 + zqLam k) := by unfold zqLam; dsimp only [lamQ]; push_cast; rfl
          rwa [heq] at h
        have hr359 := dyPow_sound _ hrDy 359
        have hr360 : dyContains (dyMul (dyPow (dyOfRat (lamQ / (1 + lamQ))) 359) (dyOfRat (lamQ / (1 + lamQ))))
            ((zqLam k / (1 + zqLam k)) ^ 360) := by
          have h := dyMul_sound hr359 hrDy; rw [← pow_succ] at h; exact h
        have hr361 : dyContains (dyMul (dyMul (dyPow (dyOfRat (lamQ / (1 + lamQ))) 359) (dyOfRat (lamQ / (1 + lamQ))))
            (dyOfRat (lamQ / (1 + lamQ)))) ((zqLam k / (1 + zqLam k)) ^ 361) := by
          have h := dyMul_sound hr360 hrDy; rw [← pow_succ] at h; exact h
        have hi2 : dyContains (dyOfRat ((1 / (1 + lamQ)) ^ 2)) ((1 / (1 + zqLam k)) ^ 2) := by
          have h := dyOfRat_sound ((1 / (1 + lamQ)) ^ 2)
          have heq : (((1 / (1 + lamQ)) ^ 2 : ℚ) : ℝ) = (1 / (1 + zqLam k)) ^ 2 := by unfold zqLam; dsimp only [lamQ]; push_cast; rfl
          rwa [heq] at h
        have hi4 : dyContains (dyOfRat ((1 / (1 + lamQ)) ^ 4)) ((1 / (1 + zqLam k)) ^ 4) := by
          have h := dyOfRat_sound ((1 / (1 + lamQ)) ^ 4)
          have heq : (((1 / (1 + lamQ)) ^ 4 : ℚ) : ℝ) = (1 / (1 + zqLam k)) ^ 4 := by unfold zqLam; dsimp only [lamQ]; push_cast; rfl
          rwa [heq] at h
        have hi6 : dyContains (dyOfRat ((1 / (1 + lamQ)) ^ 6)) ((1 / (1 + zqLam k)) ^ 6) := by
          have h := dyOfRat_sound ((1 / (1 + lamQ)) ^ 6)
          have heq : (((1 / (1 + lamQ)) ^ 6 : ℚ) : ℝ) = (1 / (1 + zqLam k)) ^ 6 := by unfold zqLam; dsimp only [lamQ]; push_cast; rfl
          rwa [heq] at h
        have ht0 := dyMul_sound (dyOfRat_sound (cN ⟨1 + k.val, by omega⟩)) (dyMul_sound hr361 hi2)
        have ht1 := dyScaleInt_sound 361 (dyMul_sound (dyOfRat_sound (cN ⟨10 + k.val, by omega⟩)) (dyMul_sound hr360 hi4))
        have ht2 := dyScaleInt_sound 130321 (dyMul_sound (dyOfRat_sound (cN ⟨19 + k.val, by omega⟩)) (dyMul_sound hr359 hi6))
        have hnext : dyContains (dyZqExpBound361Step cN acc k) (v + rTerm k) := by
          have h := dyAdd_sound hv (dyAdd_sound ht0 (dyAdd_sound ht1 ht2))
          unfold dyZqExpBound361Step; dsimp only [rTerm, lamQ] at h ⊢
          simpa only [Int.cast_ofNat] using h
        rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
        exact ih (dyZqExpBound361Step cN acc k) (v + rTerm k) hnext
    have hmain := hfold (List.finRange 9) (0, 0) 0 dyContains_zero
    have heq : 0 + ((List.finRange 9).map rTerm).sum = E cN 361 := by
      rw [zero_add]
      have hsum9 : ((List.finRange 9).map rTerm).sum = ∑ k : Fin 9, rTerm k := by rw [Fin.sum_univ_def]
      rw [hsum9]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [rTerm]; norm_num; ring
    rw [heq] at hmain
    exact hmain
  have hE_step : ∀ (cN : Fin 28 → ℚ), (∀ i, 0 ≤ cN i) → ∀ n : ℕ, 361 ≤ n →
      E cN (n + 1) ≤ (24 / 25 : ℝ) * E cN n := by
    intro cN hcN n hn
    have hn361 : (361 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub1 : n + 1 - 1 = n := by omega
    have hsub2 : n + 1 - 2 = n - 1 := by omega
    have hns1 : (n - 1) + 1 = n := by omega
    have hns2 : (n - 2) + 1 = n - 1 := by omega
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlam0 := zqLam_pos k
    have hlam16 := zqLam_le_16 k
    let r : ℝ := zqLam k / (1 + zqLam k)
    let i1 : ℝ := 1 / (1 + zqLam k)
    have hr0 : 0 ≤ r := by dsimp only [r]; positivity
    have hr16 : r ≤ 16 / 17 := by
      dsimp only [r]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hi10 : 0 ≤ i1 := by dsimp only [i1]; positivity
    have hratio0 : r ≤ 24 / 25 := by linarith
    have hratio1 : ((n + 1 : ℕ) : ℝ) * r ≤ (24 / 25 : ℝ) * (n : ℝ) := by
      have : ((n + 1 : ℕ) : ℝ) * (16 / 17 : ℝ) ≤ (24 / 25 : ℝ) * (n : ℝ) := by push_cast; linarith
      have : ((n + 1 : ℕ) : ℝ) * r ≤ ((n + 1 : ℕ) : ℝ) * (16 / 17 : ℝ) :=
        mul_le_mul_of_nonneg_left hr16 (Nat.cast_nonneg _)
      linarith
    have hratio2 : ((n + 1 : ℕ) : ℝ) ^ 2 * r ≤ (24 / 25 : ℝ) * (n : ℝ) ^ 2 := by
      have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 * (16 / 17 : ℝ) ≤ (24 / 25 : ℝ) * (n : ℝ) ^ 2 := by
        push_cast; nlinarith
      have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 * r ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (16 / 17 : ℝ) :=
        mul_le_mul_of_nonneg_left hr16 (sq_nonneg _)
      linarith
    have hc1 : (0 : ℝ) ≤ (cN ⟨1 + k.val, by omega⟩ : ℝ) := Rat.cast_nonneg.mpr (hcN _)
    have hc2 : (0 : ℝ) ≤ (cN ⟨10 + k.val, by omega⟩ : ℝ) := Rat.cast_nonneg.mpr (hcN _)
    have hc3 : (0 : ℝ) ≤ (cN ⟨19 + k.val, by omega⟩ : ℝ) := Rat.cast_nonneg.mpr (hcN _)
    have hp0 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have hp1 : r ^ n = r ^ (n - 1) * r := by conv_lhs => rw [← hns1, pow_succ]
    have hp2 : r ^ (n - 1) = r ^ (n - 2) * r := by conv_lhs => rw [← hns2, pow_succ]
    change (cN ⟨1 + k.val, by omega⟩ : ℝ) * r ^ (n + 1) * i1 ^ 2 +
      (cN ⟨10 + k.val, by omega⟩ : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1) * i1 ^ 4 +
      (cN ⟨19 + k.val, by omega⟩ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1 - 2) * i1 ^ 6 ≤
      (24 / 25 : ℝ) * ((cN ⟨1 + k.val, by omega⟩ : ℝ) * r ^ n * i1 ^ 2 +
        (cN ⟨10 + k.val, by omega⟩ : ℝ) * (n : ℝ) * r ^ (n - 1) * i1 ^ 4 +
        (cN ⟨19 + k.val, by omega⟩ : ℝ) * (n : ℝ) ^ 2 * r ^ (n - 2) * i1 ^ 6)
    rw [hsub1, hsub2]
    have ht1 : (cN ⟨1 + k.val, by omega⟩ : ℝ) * r ^ (n + 1) * i1 ^ 2 ≤
        (24 / 25 : ℝ) * ((cN ⟨1 + k.val, by omega⟩ : ℝ) * r ^ n * i1 ^ 2) := by
      rw [hp0]; have hpos : 0 ≤ (cN ⟨1 + k.val, by omega⟩ : ℝ) * r ^ n * i1 ^ 2 := by positivity
      nlinarith
    have ht2 : (cN ⟨10 + k.val, by omega⟩ : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ n * i1 ^ 4 ≤
        (24 / 25 : ℝ) * ((cN ⟨10 + k.val, by omega⟩ : ℝ) * (n : ℝ) * r ^ (n - 1) * i1 ^ 4) := by
      rw [hp1]; have hpos : 0 ≤ (cN ⟨10 + k.val, by omega⟩ : ℝ) * r ^ (n - 1) * i1 ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_left hratio1 hpos
      linarith
    have ht3 : (cN ⟨19 + k.val, by omega⟩ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n - 1) * i1 ^ 6 ≤
        (24 / 25 : ℝ) * ((cN ⟨19 + k.val, by omega⟩ : ℝ) * (n : ℝ) ^ 2 * r ^ (n - 2) * i1 ^ 6) := by
      rw [hp2]; have hpos : 0 ≤ (cN ⟨19 + k.val, by omega⟩ : ℝ) * r ^ (n - 2) * i1 ^ 6 := by positivity
      have := mul_le_mul_of_nonneg_left hratio2 hpos
      linarith
    linarith
  have hExpPart_bd : ∀ (c : Fin 28 → ℂ) (cN : Fin 28 → ℚ),
      (∀ i, 0 ≤ cN i ∧ ‖c i‖ ≤ (cN i : ℝ)) → ∀ n : ℕ, 361 ≤ n →
      ‖∑ k : Fin 9,
        (c ⟨1 + k.val, by omega⟩ * (zqPsiIdx ⟨1 + k.val, by omega⟩ n : ℂ) +
         c ⟨10 + k.val, by omega⟩ * (zqPsiIdx ⟨10 + k.val, by omega⟩ n : ℂ) +
         c ⟨19 + k.val, by omega⟩ * (zqPsiIdx ⟨19 + k.val, by omega⟩ n : ℂ))‖ ≤ E cN n := by
    intro c cN hcN n hn
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hlam0 := zqLam_pos k
    have hlam16 := zqLam_le_16 k
    have h1l : 0 < 1 + zqLam k := by linarith
    let r : ℝ := zqLam k / (1 + zqLam k)
    let i1 : ℝ := 1 / (1 + zqLam k)
    have hpsi0_bd : |psi0 (zqLam k) n| ≤ r ^ n * i1 ^ 2 := by
      unfold psi0; dsimp only [r, i1]
      rw [abs_of_nonneg (by positivity), div_pow, one_div, inv_pow, div_eq_mul_inv, pow_add, mul_inv]
      ring_nf; rfl
    have hpsi1_bd : |psi1 (zqLam k) n| ≤ (n : ℝ) * r ^ (n - 1) * i1 ^ 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [psi1, Nat.add_sub_cancel]; dsimp only [r, i1]
      rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le m), abs_of_nonneg (pow_nonneg h1l.le _)]
      have hn361 : (361 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      have habs : |2 * zqLam k - ((m + 1 : ℕ) : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have heq : ((m + 1 : ℕ) : ℝ) * (zqLam k / (1 + zqLam k)) ^ m * (1 / (1 + zqLam k)) ^ 4 =
          ((m + 1 : ℕ) : ℝ) * zqLam k ^ m / (1 + zqLam k) ^ (m + 4) := by
        rw [div_pow, one_div, inv_pow, pow_add]; field_simp [h1l.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs (pow_nonneg hlam0.le m)) (pow_nonneg h1l.le _)
    have hpsi2_bd : |psi2 (zqLam k) n| ≤ (n : ℝ) ^ 2 * r ^ (n - 2) * i1 ^ 6 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp only [psi2, Nat.add_sub_cancel]; dsimp only [r, i1]
      rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlam0.le m), abs_of_nonneg (pow_nonneg h1l.le _)]
      have hn361 : (361 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
      have hquad_lo : 0 ≤ 6 * zqLam k ^ 2 - 6 * ((m + 2 : ℕ) : ℝ) * zqLam k +
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have h1 : ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
        rw [h1]; nlinarith only [hn361, hlam0, hlam16]
      have hquad_hi : 6 * zqLam k ^ 2 - 6 * ((m + 2 : ℕ) : ℝ) * zqLam k +
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
        rw [h1]; nlinarith only [hn361, hlam0, hlam16]
      have habs : |6 * zqLam k ^ 2 - 6 * ((m + 2 : ℕ) : ℝ) * zqLam k +
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)| ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        rw [abs_of_nonneg hquad_lo]; exact hquad_hi
      have heq : ((m + 2 : ℕ) : ℝ) ^ 2 * (zqLam k / (1 + zqLam k)) ^ m * (1 / (1 + zqLam k)) ^ 6 =
          ((m + 2 : ℕ) : ℝ) ^ 2 * zqLam k ^ m / (1 + zqLam k) ^ (m + 6) := by
        rw [div_pow, one_div, inv_pow, pow_add]; field_simp [h1l.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs (pow_nonneg hlam0.le m)) (pow_nonneg h1l.le _)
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
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, zqPsiIdx,
      hk1, hk1', hk2, hk2a, hk2b, hk3, hk3a, hk3b, ↓reduceDIte, ↓reduceIte, hidx1, hidx2, hidx3]
    have h1 := mul_le_mul (hcN ⟨1 + k.val, by omega⟩).2 hpsi0_bd (abs_nonneg _) (Rat.cast_nonneg.mpr (hcN _).1)
    have h2 := mul_le_mul (hcN ⟨10 + k.val, by omega⟩).2 hpsi1_bd (abs_nonneg _) (Rat.cast_nonneg.mpr (hcN _).1)
    have h3 := mul_le_mul (hcN ⟨19 + k.val, by omega⟩).2 hpsi2_bd (abs_nonneg _) (Rat.cast_nonneg.mpr (hcN _).1)
    linarith
  let M : ℕ → ℝ := fun m =>
    (cfN 0 : ℝ) * E cgN (361 + m) + (cgN 0 : ℝ) * E cfN (361 + m) +
      ((361 + m + 1 : ℕ) : ℝ) * E cfN (361 + m) * E cgN (361 + m)
  have hM_nn : ∀ m : ℕ, 0 ≤ M m := fun m => by
    dsimp only [M]
    have h1 : (0 : ℝ) ≤ (cfN 0 : ℝ) := Rat.cast_nonneg.mpr (hcf0 0).1
    have h2 : (0 : ℝ) ≤ (cgN 0 : ℝ) := Rat.cast_nonneg.mpr (hcg0 0).1
    have h3 := hE_nn cfN (fun i => (hcf0 i).1) (361 + m)
    have h4 := hE_nn cgN (fun i => (hcg0 i).1) (361 + m)
    positivity
  have hM_step : ∀ m : ℕ, M (m + 1) ≤ (24 / 25 : ℝ) * M m := by
    intro m; dsimp only [M]
    have hadd : 361 + (m + 1) = (361 + m) + 1 := by omega
    rw [hadd]
    have hEf := hE_step cfN (fun i => (hcf0 i).1) (361 + m) (by omega)
    have hEg := hE_step cgN (fun i => (hcg0 i).1) (361 + m) (by omega)
    have hEf0 := hE_nn cfN (fun i => (hcf0 i).1) (361 + m)
    have hEg0 := hE_nn cgN (fun i => (hcg0 i).1) (361 + m)
    have hcf0_nn : (0 : ℝ) ≤ (cfN 0 : ℝ) := Rat.cast_nonneg.mpr (hcf0 0).1
    have hcg0_nn : (0 : ℝ) ≤ (cgN 0 : ℝ) := Rat.cast_nonneg.mpr (hcg0 0).1
    have hmul : E cfN ((361 + m) + 1) * E cgN ((361 + m) + 1) ≤
        ((24 / 25 : ℝ) * E cfN (361 + m)) * ((24 / 25 : ℝ) * E cgN (361 + m)) :=
      mul_le_mul hEf hEg (hE_nn cgN (fun i => (hcg0 i).1) _) (by positivity)
    have hrat : (((361 + m) + 1 + 1 : ℕ) : ℝ) * ((24 / 25 : ℝ) * (24 / 25 : ℝ)) ≤
        (24 / 25 : ℝ) * ((361 + m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : (((361 + m) + 1 + 1 : ℕ) : ℝ) * E cfN ((361 + m) + 1) * E cgN ((361 + m) + 1) ≤
        (24 / 25 : ℝ) * (((361 + m + 1 : ℕ) : ℝ) * E cfN (361 + m) * E cgN (361 + m)) := by
      have hA : (((361 + m) + 1 + 1 : ℕ) : ℝ) * (E cfN ((361 + m) + 1) * E cgN ((361 + m) + 1)) ≤
          (((361 + m) + 1 + 1 : ℕ) : ℝ) * (((24 / 25 : ℝ) * (24 / 25 : ℝ)) * (E cfN (361 + m) * E cgN (361 + m))) := by
        have := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg ((361 + m) + 1 + 1))
        linarith
      have hB := mul_le_mul_of_nonneg_right hrat (mul_nonneg hEf0 hEg0)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hEg hcf0_nn
    have h2 := mul_le_mul_of_nonneg_left hEf hcg0_nn
    linarith
  have hpt_le : ∀ m : ℕ, |zqSeriesCoeff cf cg (361 + m)| ≤ M m := by
    intro m; let n : ℕ := 361 + m
    let ufE : ℂ := ∑ k : Fin 9,
      (cf ⟨1 + k.val, by omega⟩ * (zqPsiIdx ⟨1 + k.val, by omega⟩ n : ℂ) +
       cf ⟨10 + k.val, by omega⟩ * (zqPsiIdx ⟨10 + k.val, by omega⟩ n : ℂ) +
       cf ⟨19 + k.val, by omega⟩ * (zqPsiIdx ⟨19 + k.val, by omega⟩ n : ℂ))
    let ugE : ℂ := ∑ k : Fin 9,
      (cg ⟨1 + k.val, by omega⟩ * (zqPsiIdx ⟨1 + k.val, by omega⟩ n : ℂ) +
       cg ⟨10 + k.val, by omega⟩ * (zqPsiIdx ⟨10 + k.val, by omega⟩ n : ℂ) +
       cg ⟨19 + k.val, by omega⟩ * (zqPsiIdx ⟨19 + k.val, by omega⟩ n : ℂ))
    have huf : zqCoeff cf n = cf 0 * (psiConst n : ℂ) + ufE := by
      unfold zqCoeff; rw [sum_fin28_eq]; simp [zqPsiIdx, ufE]
    have hug : zqCoeff cg n = cg 0 * (psiConst n : ℂ) + ugE := by
      unfold zqCoeff; rw [sum_fin28_eq]; simp [zqPsiIdx, ugE]
    have hre0 : (cf 0 * (psiConst n : ℂ) * star (cg 0 * (psiConst n : ℂ))).re = 0 := by
      have heq : cf 0 * (psiConst n : ℂ) * star (cg 0 * (psiConst n : ℂ)) =
          (((psiConst n) ^ 2 : ℝ) : ℂ) * (cf 0 * star (cg 0)) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [heq, Complex.re_ofReal_mul, horth, mul_zero]
    have hexpand : (zqCoeff cf n * star (zqCoeff cg n)).re =
        (cf 0 * (psiConst n : ℂ) * star ugE).re +
        (ufE * star (cg 0 * (psiConst n : ℂ))).re +
        (ufE * star ugE).re := by
      rw [huf, hug, star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re,
        Complex.add_re, hre0, zero_add]; ring
    have hpc_nn : 0 ≤ psiConst n := by
      unfold psiConst; exact mul_nonneg (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr (psiConstRat_nonneg n))
    have hpc1 := succ_mul_psiConst_le_one n
    have huf_bd : ‖ufE‖ ≤ E cfN n := hExpPart_bd cf cfN hcf0 n (by omega)
    have hug_bd : ‖ugE‖ ≤ E cgN n := hExpPart_bd cg cgN hcg0 n (by omega)
    unfold zqSeriesCoeff
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hexpand]
    have htri : |(cf 0 * (psiConst n : ℂ) * star ugE).re +
        (ufE * star (cg 0 * (psiConst n : ℂ))).re + (ufE * star ugE).re| ≤
        ‖cf 0 * (psiConst n : ℂ) * star ugE‖ +
        ‖ufE * star (cg 0 * (psiConst n : ℂ))‖ + ‖ufE * star ugE‖ := by
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      exact add_le_add (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
        (Complex.abs_re_le_norm _)
    have hbA : ((n + 1 : ℕ) : ℝ) * ‖cf 0 * (psiConst n : ℂ) * star ugE‖ ≤ (cfN 0 : ℝ) * E cgN n := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hpc_nn]
      have h1 : ((n + 1 : ℕ) : ℝ) * (‖cf 0‖ * psiConst n * ‖ugE‖) =
          (((n + 1 : ℕ) : ℝ) * psiConst n) * (‖cf 0‖ * ‖ugE‖) := by ring
      rw [h1]
      have h2 := mul_le_mul (hcf0 0).2 hug_bd (norm_nonneg _) (Rat.cast_nonneg.mpr (hcf0 0).1)
      have h3 := mul_le_mul hpc1 h2 (by positivity) zero_le_one
      linarith
    have hbB : ((n + 1 : ℕ) : ℝ) * ‖ufE * star (cg 0 * (psiConst n : ℂ))‖ ≤ (cgN 0 : ℝ) * E cfN n := by
      rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpc_nn]
      have h1 : ((n + 1 : ℕ) : ℝ) * (‖ufE‖ * (‖cg 0‖ * psiConst n)) =
          (((n + 1 : ℕ) : ℝ) * psiConst n) * (‖cg 0‖ * ‖ufE‖) := by ring
      rw [h1]
      have h2 := mul_le_mul (hcg0 0).2 huf_bd (norm_nonneg _) (Rat.cast_nonneg.mpr (hcg0 0).1)
      have h3 := mul_le_mul hpc1 h2 (by positivity) zero_le_one
      linarith
    have hbC : ((n + 1 : ℕ) : ℝ) * ‖ufE * star ugE‖ ≤ ((n + 1 : ℕ) : ℝ) * E cfN n * E cgN n := by
      rw [norm_mul, norm_star]
      have h2 := mul_le_mul huf_bd hug_bd (norm_nonneg _) (hE_nn cfN (fun i => (hcf0 i).1) n)
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n + 1))
      linarith
    have hmul_tri := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (n + 1))
    dsimp only [M]; linarith
  obtain ⟨hM_sum, hM_tsum⟩ := tsum_le_of_ratio_decay (by norm_num : (0 : ℝ) ≤ 24 / 25)
    (by norm_num) hM_nn hM_step
  have hsum : Summable (fun m : ℕ => |zqSeriesCoeff cf cg (361 + m)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_le hM_sum
  refine ⟨hsum, (hsum.tsum_le_tsum hpt_le hM_sum).trans (hM_tsum.trans ?_)⟩
  have hM0_dy := dyScaleInt_sound 25
    (dyAdd_sound (dyAdd_sound (dyMul_sound (dyOfRat_sound (cfN 0)) (hE_dy361 cgN))
      (dyMul_sound (dyOfRat_sound (cgN 0)) (hE_dy361 cfN)))
      (dyScaleInt_sound 362 (dyMul_sound (hE_dy361 cfN) (hE_dy361 cgN))))
  have hM0_eq : M 0 / (1 - 24 / 25 : ℝ) =
      (25 : ℝ) * ((cfN 0 : ℝ) * E cgN 361 + (cgN 0 : ℝ) * E cfN 361 +
        (362 : ℝ) * (E cfN 361 * E cgN 361)) := by
    dsimp only [M]; rw [Nat.add_zero]; push_cast; ring
  rw [hM0_eq]
  unfold dyZqTailBound361Q
  push_cast
  rw [le_div_iff₀ dyScale_posR]
  have h2 := hM0_dy.2
  push_cast at h2
  exact h2.trans (by exact_mod_cast le_max_right (0 : ℤ) _)

end ComplexGrothendieckUB
