module

public import ComplexGrothendieckUB.RatIntervalCert


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology Polynomial


def dyScaleNat : ℕ := 1208925819614629174706176
def dyScale : ℤ := 1208925819614629174706176
def dyScaleM1 : ℤ := 1208925819614629174706175

lemma dyScale_pos : (0 : ℤ) < dyScale := by decide
lemma dyScale_posR : (0 : ℝ) < (dyScale : ℝ) := by exact_mod_cast dyScale_pos

def dyContains (I : ℤ × ℤ) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x * (dyScale : ℝ) ∧ x * (dyScale : ℝ) ≤ (I.2 : ℝ)

def dyLo : ℤ → ℤ
  | Int.ofNat n => Int.ofNat (n / dyScaleNat)
  | Int.negSucc n => Int.negSucc (n / dyScaleNat)

def dyHi (x : ℤ) : ℤ := dyLo (x + dyScaleM1)

lemma dyLo_eq_ediv (x : ℤ) : dyLo x = x / dyScale := by
  cases x <;> rfl

lemma dyHi_eq_ediv (x : ℤ) : dyHi x = (x + (dyScale - 1)) / dyScale := by
  unfold dyHi
  rw [dyLo_eq_ediv]
  rfl

lemma dyLo_mul_le (x : ℤ) : dyLo x * dyScale ≤ x := by
  rw [dyLo_eq_ediv]
  exact Int.ediv_mul_le x (ne_of_gt dyScale_pos)

lemma le_dyHi_mul (x : ℤ) : x ≤ dyHi x * dyScale := by
  rw [dyHi_eq_ediv]
  have hpos := dyScale_pos
  have hmod := Int.emod_lt_of_pos (x + (dyScale - 1)) hpos
  have hdiv := Int.mul_ediv_add_emod (x + (dyScale - 1)) dyScale
  have hcomm : dyScale * ((x + (dyScale - 1)) / dyScale) = ((x + (dyScale - 1)) / dyScale) * dyScale := mul_comm _ _
  omega

lemma dyLo_mul_leR (x : ℤ) : ((dyLo x : ℤ) : ℝ) * (dyScale : ℝ) ≤ (x : ℝ) := by
  exact_mod_cast dyLo_mul_le x

lemma le_dyHi_mulR (x : ℤ) : (x : ℝ) ≤ ((dyHi x : ℤ) : ℝ) * (dyScale : ℝ) := by
  exact_mod_cast le_dyHi_mul x

def dyOfRat (q : ℚ) : ℤ × ℤ :=
  let n : ℤ := q.num * dyScale
  let d : ℤ := (q.den : ℤ)
  (n / d, (n + (d - 1)) / d)

lemma dyOfRat_sound (q : ℚ) : dyContains (dyOfRat q) (q : ℝ) := by
  unfold dyContains dyOfRat
  dsimp only
  have hd_pos : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.pos
  have hd_posR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq]
  have hloZ : (q.num * dyScale) / (q.den : ℤ) * (q.den : ℤ) ≤ q.num * dyScale :=
    Int.ediv_mul_le _ (ne_of_gt hd_pos)
  have hhiZ : q.num * dyScale ≤ ((q.num * dyScale + ((q.den : ℤ) - 1)) / (q.den : ℤ)) * (q.den : ℤ) := by
    have hmod := Int.emod_lt_of_pos (q.num * dyScale + ((q.den : ℤ) - 1)) hd_pos
    have hdiv := Int.mul_ediv_add_emod (q.num * dyScale + ((q.den : ℤ) - 1)) (q.den : ℤ)
    have hcomm : (q.den : ℤ) * ((q.num * dyScale + ((q.den : ℤ) - 1)) / (q.den : ℤ)) =
        ((q.num * dyScale + ((q.den : ℤ) - 1)) / (q.den : ℤ)) * (q.den : ℤ) := mul_comm _ _
    omega
  have hloR : (((q.num * dyScale) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (dyScale : ℝ) := by
    exact_mod_cast hloZ
  have hhiR : (q.num : ℝ) * (dyScale : ℝ) ≤
      ((((q.num * dyScale + ((q.den : ℤ) - 1)) / (q.den : ℤ) : ℤ) : ℝ)) * (q.den : ℝ) := by
    exact_mod_cast hhiZ
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd_posR]; exact hloR
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd_posR]; exact hhiR

lemma dyContains_zero : dyContains (0, 0) 0 := by simp [dyContains]

def dyAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

lemma dyAdd_sound {a b : ℤ × ℤ} {x y : ℝ} (hx : dyContains a x) (hy : dyContains b y) :
    dyContains (dyAdd a b) (x + y) := by
  unfold dyContains dyAdd at *; push_cast; constructor <;> linarith

def dySub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)

lemma dySub_sound {a b : ℤ × ℤ} {x y : ℝ} (hx : dyContains a x) (hy : dyContains b y) :
    dyContains (dySub a b) (x - y) := by
  unfold dyContains dySub at *; push_cast; constructor <;> linarith

def dyNeg (a : ℤ × ℤ) : ℤ × ℤ := (-a.2, -a.1)

lemma dyNeg_sound {a : ℤ × ℤ} {x : ℝ} (hx : dyContains a x) :
    dyContains (dyNeg a) (-x) := by
  unfold dyContains dyNeg at *; push_cast; constructor <;> linarith

def intNonneg : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intNonpos : ℤ → Bool
  | Int.ofNat 0 => true
  | Int.negSucc _ => true
  | Int.ofNat (_ + 1) => false

def intLe (x y : ℤ) : Bool := intNonneg (y - x)
def intMin (x y : ℤ) : ℤ := if intLe x y then x else y
def intMax (x y : ℤ) : ℤ := if intLe x y then y else x

private lemma intNonneg_iff (x : ℤ) : intNonneg x = true ↔ 0 ≤ x := by
  cases x <;> simp [intNonneg]

private lemma intNonpos_iff (x : ℤ) : intNonpos x = true ↔ x ≤ 0 := by
  cases x with
  | ofNat n => cases n <;> simp [intNonpos]
  | negSucc n => simp [intNonpos]; omega

private lemma intLe_iff (x y : ℤ) : intLe x y = true ↔ x ≤ y := by
  unfold intLe; rw [intNonneg_iff]; omega

private lemma intMin_le_left (x y : ℤ) : intMin x y ≤ x := by
  unfold intMin; split_ifs with h
  · exact le_rfl
  · have : ¬(x ≤ y) := fun hx => h ((intLe_iff x y).mpr hx)
    omega

private lemma intMin_le_right (x y : ℤ) : intMin x y ≤ y := by
  unfold intMin; split_ifs with h
  · exact (intLe_iff x y).mp h
  · exact le_rfl

private lemma left_le_intMax (x y : ℤ) : x ≤ intMax x y := by
  unfold intMax; split_ifs with h
  · exact (intLe_iff x y).mp h
  · exact le_rfl

private lemma right_le_intMax (x y : ℤ) : y ≤ intMax x y := by
  unfold intMax; split_ifs with h
  · exact le_rfl
  · have : ¬(x ≤ y) := fun hx => h ((intLe_iff x y).mpr hx)
    omega

def dyMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  match a, b with
  | (a1, a2), (b1, b2) =>
    if intNonneg a1 then
      if intNonneg b1 then (dyLo (a1 * b1), dyHi (a2 * b2))
      else if intNonpos b2 then (dyLo (a2 * b1), dyHi (a1 * b2))
      else (dyLo (a2 * b1), dyHi (a2 * b2))
    else if intNonpos a2 then
      if intNonneg b1 then (dyLo (a1 * b2), dyHi (a2 * b1))
      else if intNonpos b2 then (dyLo (a2 * b2), dyHi (a1 * b1))
      else (dyLo (a1 * b2), dyHi (a1 * b1))
    else
      if intNonneg b1 then (dyLo (a1 * b2), dyHi (a2 * b2))
      else if intNonpos b2 then (dyLo (a2 * b1), dyHi (a1 * b1))
      else (dyLo (intMin (a1 * b2) (a2 * b1)), dyHi (intMax (a1 * b1) (a2 * b2)))

lemma dyMul_sound {a b : ℤ × ℤ} {x y : ℝ} (hx : dyContains a x) (hy : dyContains b y) :
    dyContains (dyMul a b) (x * y) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold dyContains dyMul at *
  dsimp only at *
  set S : ℝ := (dyScale : ℝ)
  have hS : 0 < S := dyScale_posR
  have hprod : (x * y) * S * S = (x * S) * (y * S) := by ring
  have hclose : ∀ lo hi : ℤ, (lo : ℝ) ≤ (x * S) * (y * S) → (x * S) * (y * S) ≤ (hi : ℝ) →
      ((dyLo lo : ℤ) : ℝ) ≤ x * y * S ∧ x * y * S ≤ ((dyHi hi : ℤ) : ℝ) := by
    intro lo hi hlo hhi
    have hdl := dyLo_mul_leR lo
    have hdh := le_dyHi_mulR hi
    dsimp only [S] at hlo hhi hprod ⊢
    exact ⟨le_of_mul_le_mul_right (by linarith) hS, le_of_mul_le_mul_right (by linarith) hS⟩
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
  · have ha1R : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (intNonneg_iff a1).mp ha1
    have hb1R : (0 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast (intNonneg_iff b1).mp hb1
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha1R : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (intNonneg_iff a1).mp ha1
    have hb2R : (b2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff b2).mp hb2
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha1R : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (intNonneg_iff a1).mp ha1
    have hb1R : (b1 : ℝ) ≤ 0 := by
      have : ¬(0 ≤ b1) := fun h => hb1 ((intNonneg_iff b1).mpr h)
      exact_mod_cast (show b1 ≤ 0 by omega)
    have hb2R : (0 : ℝ) ≤ (b2 : ℝ) := by
      have : ¬(b2 ≤ 0) := fun h => hb2 ((intNonpos_iff b2).mpr h)
      exact_mod_cast (show 0 ≤ b2 by omega)
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha2R : (a2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff a2).mp ha2
    have hb3R : (0 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast (intNonneg_iff b1).mp hb3
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha2R : (a2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff a2).mp ha2
    have hb4R : (b2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff b2).mp hb4
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha2R : (a2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff a2).mp ha2
    have hb3R : (b1 : ℝ) ≤ 0 := by
      have : ¬(0 ≤ b1) := fun h => hb3 ((intNonneg_iff b1).mpr h)
      exact_mod_cast (show b1 ≤ 0 by omega)
    have hb4R : (0 : ℝ) ≤ (b2 : ℝ) := by
      have : ¬(b2 ≤ 0) := fun h => hb4 ((intNonpos_iff b2).mpr h)
      exact_mod_cast (show 0 ≤ b2 by omega)
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha1R : (a1 : ℝ) ≤ 0 := by
      have : ¬(0 ≤ a1) := fun h => ha1 ((intNonneg_iff a1).mpr h)
      exact_mod_cast (show a1 ≤ 0 by omega)
    have ha2R : (0 : ℝ) ≤ (a2 : ℝ) := by
      have : ¬(a2 ≤ 0) := fun h => ha2 ((intNonpos_iff a2).mpr h)
      exact_mod_cast (show 0 ≤ a2 by omega)
    have hb5R : (0 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast (intNonneg_iff b1).mp hb5
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha1R : (a1 : ℝ) ≤ 0 := by
      have : ¬(0 ≤ a1) := fun h => ha1 ((intNonneg_iff a1).mpr h)
      exact_mod_cast (show a1 ≤ 0 by omega)
    have ha2R : (0 : ℝ) ≤ (a2 : ℝ) := by
      have : ¬(a2 ≤ 0) := fun h => ha2 ((intNonpos_iff a2).mpr h)
      exact_mod_cast (show 0 ≤ a2 by omega)
    have hb6R : (b2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff b2).mp hb6
    exact hclose _ _ (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
                     (by push_cast; nlinarith [hx.1, hx.2, hy.1, hy.2])
  · have ha1R : (a1 : ℝ) ≤ 0 := by
      have : ¬(0 ≤ a1) := fun h => ha1 ((intNonneg_iff a1).mpr h)
      exact_mod_cast (show a1 ≤ 0 by omega)
    have ha2R : (0 : ℝ) ≤ (a2 : ℝ) := by
      have : ¬(a2 ≤ 0) := fun h => ha2 ((intNonpos_iff a2).mpr h)
      exact_mod_cast (show 0 ≤ a2 by omega)
    have hb5R : (b1 : ℝ) ≤ 0 := by
      have : ¬(0 ≤ b1) := fun h => hb5 ((intNonneg_iff b1).mpr h)
      exact_mod_cast (show b1 ≤ 0 by omega)
    have hb6R : (0 : ℝ) ≤ (b2 : ℝ) := by
      have : ¬(b2 ≤ 0) := fun h => hb6 ((intNonpos_iff b2).mpr h)
      exact_mod_cast (show 0 ≤ b2 by omega)
    have hmin1 : ((intMin (a1 * b2) (a2 * b1) : ℤ) : ℝ) ≤ (a1 : ℝ) * (b2 : ℝ) := by
      exact_mod_cast intMin_le_left (a1 * b2) (a2 * b1)
    have hmin2 : ((intMin (a1 * b2) (a2 * b1) : ℤ) : ℝ) ≤ (a2 : ℝ) * (b1 : ℝ) := by
      exact_mod_cast intMin_le_right (a1 * b2) (a2 * b1)
    have hmax1 : (a1 : ℝ) * (b1 : ℝ) ≤ ((intMax (a1 * b1) (a2 * b2) : ℤ) : ℝ) := by
      exact_mod_cast left_le_intMax (a1 * b1) (a2 * b2)
    have hmax2 : (a2 : ℝ) * (b2 : ℝ) ≤ ((intMax (a1 * b1) (a2 * b2) : ℤ) : ℝ) := by
      exact_mod_cast right_le_intMax (a1 * b1) (a2 * b2)
    refine hclose _ _ ?_ ?_
    · rcases le_or_gt 0 (x * S) with hxs | hxs
      · rcases le_or_gt 0 (y * S) with hys | hys
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmin1, hmin2]
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmin2]
      · rcases le_or_gt 0 (y * S) with hys | hys
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmin1]
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmin1, hmin2]
    · rcases le_or_gt 0 (x * S) with hxs | hxs
      · rcases le_or_gt 0 (y * S) with hys | hys
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmax2]
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmax1, hmax2]
      · rcases le_or_gt 0 (y * S) with hys | hys
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmax1, hmax2]
        · nlinarith [hx.1, hx.2, hy.1, hy.2, hmax1]

def dySq (a : ℤ × ℤ) : ℤ × ℤ :=
  match a with
  | (a1, a2) =>
    if intNonneg a1 then (dyLo (a1 * a1), dyHi (a2 * a2))
    else if intNonpos a2 then (dyLo (a2 * a2), dyHi (a1 * a1))
    else (0, dyHi (intMax (a1 * a1) (a2 * a2)))

lemma dySq_sound {a : ℤ × ℤ} {x : ℝ} (hx : dyContains a x) :
    dyContains (dySq a) (x ^ 2) := by
  rcases a with ⟨a1, a2⟩
  unfold dyContains dySq at *
  dsimp only at *
  have hS : (0 : ℝ) < (dyScale : ℝ) := dyScale_posR
  have hsq : x ^ 2 * (dyScale : ℝ) * (dyScale : ℝ) = (x * (dyScale : ℝ)) ^ 2 := by ring
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (intNonneg_iff a1).mp h1
    have hdl := dyLo_mul_leR (a1 * a1)
    have hdh := le_dyHi_mulR (a2 * a2)
    push_cast at hdl hdh
    exact ⟨le_of_mul_le_mul_right (by nlinarith [hx.1, hx.2, hsq]) hS,
           le_of_mul_le_mul_right (by nlinarith [hx.1, hx.2, hsq]) hS⟩
  · have h2R : (a2 : ℝ) ≤ 0 := by exact_mod_cast (intNonpos_iff a2).mp h2
    have hdl := dyLo_mul_leR (a2 * a2)
    have hdh := le_dyHi_mulR (a1 * a1)
    push_cast at hdl hdh
    exact ⟨le_of_mul_le_mul_right (by nlinarith [hx.1, hx.2, hsq]) hS,
           le_of_mul_le_mul_right (by nlinarith [hx.1, hx.2, hsq]) hS⟩
  · have hdh := le_dyHi_mulR (intMax (a1 * a1) (a2 * a2))
    have hm1 : (a1 : ℝ) * (a1 : ℝ) ≤ ((intMax (a1 * a1) (a2 * a2) : ℤ) : ℝ) := by
      exact_mod_cast left_le_intMax (a1 * a1) (a2 * a2)
    have hm2 : (a2 : ℝ) * (a2 : ℝ) ≤ ((intMax (a1 * a1) (a2 * a2) : ℤ) : ℝ) := by
      exact_mod_cast right_le_intMax (a1 * a1) (a2 * a2)
    constructor
    · push_cast; positivity
    · refine le_of_mul_le_mul_right ?_ hS
      rcases le_or_gt 0 (x * (dyScale : ℝ)) with hxS | hxS
      · nlinarith [hx.2, hsq, hm2, hdh]
      · nlinarith [hx.1, hsq, hm1, hdh]

def dySqNonneg (a : ℤ × ℤ) : ℤ × ℤ :=
  match a with
  | (a1, a2) =>
    let lo := if intNonneg a1 then dyLo (a1 * a1) else 0
    (lo, dyHi (a2 * a2))

lemma dySqNonneg_sound {a : ℤ × ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hx : dyContains a x) :
    dyContains (dySqNonneg a) (x ^ 2) := by
  rcases a with ⟨a1, a2⟩
  unfold dyContains dySqNonneg at *
  dsimp only at *
  have hS : (0 : ℝ) < (dyScale : ℝ) := dyScale_posR
  have hsq : x ^ 2 * (dyScale : ℝ) * (dyScale : ℝ) = (x * (dyScale : ℝ)) ^ 2 := by ring
  have hdh := le_dyHi_mulR (a2 * a2)
  push_cast at hdh
  constructor
  · split_ifs with h1
    · have h1R : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (intNonneg_iff a1).mp h1
      have hdl := dyLo_mul_leR (a1 * a1)
      push_cast at hdl
      exact le_of_mul_le_mul_right (by nlinarith [hx.1, hsq]) hS
    · push_cast; positivity
  · exact le_of_mul_le_mul_right (by nlinarith [hx.2, hsq, mul_nonneg hx0 hS.le]) hS

def dyPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (dyScale, dyScale)
  | n + 1 =>
      let h := dyPow a ((n + 1) / 2)
      let sq := dyMul h h
      if (n + 1) % 2 = 0 then sq else dyMul a sq

lemma dyPow_sound (a : ℤ × ℤ) {x : ℝ} (hx : dyContains a x) :
    ∀ n : ℕ, dyContains (dyPow a n) (x ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [dyPow, dyContains]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hh := ih ((m + 1) / 2) hlt
      have hsq := dyMul_sound hh hh
      unfold dyPow
      dsimp only
      split_ifs with heven
      · have heq : x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2) = x ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rwa [heq] at hsq
      · have hmul := dyMul_sound hx hsq
        have heq : x * (x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2)) = x ^ (m + 1) := by
          rw [← pow_add, ← pow_succ']; congr 1; omega
        rwa [heq] at hmul

def dyPow64 (a : ℤ × ℤ) : ℤ × ℤ :=
  let a2 := dySqNonneg a
  let a4 := dySqNonneg a2
  let a8 := dySqNonneg a4
  let a16 := dySqNonneg a8
  let a32 := dySqNonneg a16
  dySqNonneg a32

lemma dyPow64_sound {a : ℤ × ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hx : dyContains a x) :
    dyContains (dyPow64 a) (x ^ 64) := by
  have h2 := dySqNonneg_sound hx0 hx
  have h4 := dySqNonneg_sound (sq_nonneg x) h2
  have h8 := dySqNonneg_sound (sq_nonneg _) h4
  have h16 := dySqNonneg_sound (sq_nonneg _) h8
  have h32 := dySqNonneg_sound (sq_nonneg _) h16
  have h64 := dySqNonneg_sound (sq_nonneg _) h32
  have heq : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 64 := by ring
  rwa [heq] at h64

def dyScaleInt (c : ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  if intNonneg c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

lemma dyScaleInt_sound (c : ℤ) {a : ℤ × ℤ} {x : ℝ} (hx : dyContains a x) :
    dyContains (dyScaleInt c a) ((c : ℝ) * x) := by
  unfold dyContains dyScaleInt at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (intNonneg_iff c).mp hc
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]
  · have hcR : (c : ℝ) ≤ 0 := by
      have : ¬(0 ≤ c) := fun h => hc ((intNonneg_iff c).mpr h)
      exact_mod_cast (show c ≤ 0 by omega)
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]

def dyDivPosInt (d : ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 / d, (a.2 + (d - 1)) / d)

lemma dyDivPosInt_sound {d : ℤ} (hd : 0 < d) {a : ℤ × ℤ} {x : ℝ} (hx : dyContains a x) :
    dyContains (dyDivPosInt d a) (x / (d : ℝ)) := by
  unfold dyContains dyDivPosInt at *
  dsimp only
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hloZ : (a.1 / d) * d ≤ a.1 := Int.ediv_mul_le a.1 (ne_of_gt hd)
  have hhiZ : a.2 ≤ ((a.2 + (d - 1)) / d) * d := by
    have hmod := Int.emod_lt_of_pos (a.2 + (d - 1)) hd
    have hdiv := Int.mul_ediv_add_emod (a.2 + (d - 1)) d
    have hcomm : d * ((a.2 + (d - 1)) / d) = ((a.2 + (d - 1)) / d) * d := mul_comm _ _
    omega
  have hloR : ((a.1 / d : ℤ) : ℝ) * (d : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hloZ
  have hhiR : (a.2 : ℝ) ≤ (((a.2 + (d - 1)) / d : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast hhiZ
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hdR]; linarith [hx.1]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hdR]; linarith [hx.2]

def dyAbsHi (I : ℤ × ℤ) : ℤ := intMax (-I.1) I.2

lemma dyAbsHi_sound {I : ℤ × ℤ} {x : ℝ} (hI : dyContains I x) :
    |x| * (dyScale : ℝ) ≤ (dyAbsHi I : ℝ) := by
  unfold dyContains dyAbsHi at *
  have hS : 0 < (dyScale : ℝ) := dyScale_posR
  rw [← abs_of_pos hS, ← abs_mul, abs_le]
  have h1 : (-I.1 : ℝ) ≤ (intMax (-I.1) I.2 : ℤ) := by exact_mod_cast left_le_intMax (-I.1) I.2
  have h2 : (I.2 : ℝ) ≤ (intMax (-I.1) I.2 : ℤ) := by exact_mod_cast right_le_intMax (-I.1) I.2
  constructor <;> linarith [hI.1, hI.2]

def dyPi : ℤ × ℤ := (3797952473636338292504346, 3797952473636339501430167)
def dySqrtPi : ℤ × ℤ := (2142765224435055460578625, 2142765224435057878430265)

private lemma dyPi_eq : dyPi = ((dyOfRat piLoQ).1, (dyOfRat piHiQ).2) := by decide +kernel
private lemma dySqrtPi_eq : dySqrtPi = ((dyOfRat sqrtPiLoQ).1, (dyOfRat sqrtPiHiQ).2) := by decide +kernel

lemma dyPi_sound : dyContains dyPi Real.pi := by
  rw [dyPi_eq]
  have hpi := pi_ivl_contains
  have hlo := dyOfRat_sound piLoQ
  have hhi := dyOfRat_sound piHiQ
  unfold dyContains at *
  have hS := dyScale_posR
  constructor
  · exact hlo.1.trans (mul_le_mul_of_nonneg_right hpi.1 hS.le)
  · exact (mul_le_mul_of_nonneg_right hpi.2 hS.le).trans hhi.2

lemma dySqrtPi_sound : dyContains dySqrtPi (Real.sqrt Real.pi) := by
  rw [dySqrtPi_eq]
  have hsp := sqrtPi_ivl_contains
  have hlo := dyOfRat_sound sqrtPiLoQ
  have hhi := dyOfRat_sound sqrtPiHiQ
  unfold dyContains at *
  have hS := dyScale_posR
  constructor
  · exact hlo.1.trans (mul_le_mul_of_nonneg_right hsp.1 hS.le)
  · exact (mul_le_mul_of_nonneg_right hsp.2 hS.le).trans hhi.2


def dyPsiConstSeqAux (n : ℕ) (cur : ℤ × ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [cur]
  | rem + 1 =>
      let nxt := dyDivPosInt (2 * ((n + 2 : ℕ) : ℤ)) (dyScaleInt (2 * (n : ℤ) + 1) cur)
      cur :: dyPsiConstSeqAux (n + 1) nxt rem

def dyPsiConstSeq (K : ℕ) : List (ℤ × ℤ) :=
  dyPsiConstSeqAux 0 (dyOfRat (1 / 2)) K

lemma dyPsiConstSeqAux_sound : ∀ (rem n : ℕ) (cur : ℤ × ℤ),
    dyContains cur (psiConstRat n : ℝ) →
    (dyPsiConstSeqAux n cur rem).length = rem + 1 ∧
    ∀ i ≤ rem, dyContains ((dyPsiConstSeqAux n cur rem).getD i (0, 0)) (psiConstRat (n + i) : ℝ)
  | 0, n, cur, hcur => by
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [dyPsiConstSeqAux] using hcur
  | rem + 1, n, cur, hcur => by
      let nxt := dyDivPosInt (2 * ((n + 2 : ℕ) : ℤ)) (dyScaleInt (2 * (n : ℤ) + 1) cur)
      have hnxt : dyContains nxt (psiConstRat (n + 1) : ℝ) := by
        have h1 := dyDivPosInt_sound (by omega : (0 : ℤ) < 2 * ((n + 2 : ℕ) : ℤ))
          (dyScaleInt_sound (2 * (n : ℤ) + 1) hcur)
        have heq : (((2 * (n : ℤ) + 1 : ℤ) : ℝ) * (psiConstRat n : ℝ)) / ((2 * ((n + 2 : ℕ) : ℤ) : ℤ) : ℝ) =
            (psiConstRat (n + 1) : ℝ) := by
          rw [psiConstRat]; push_cast; ring
        rwa [heq] at h1
      have ⟨hlen, hrec⟩ := dyPsiConstSeqAux_sound rem (n + 1) nxt hnxt
      refine ⟨?_, fun i hi => ?_⟩
      · unfold dyPsiConstSeqAux; simp only [List.length_cons]; exact congrArg (· + 1) hlen
      · cases i with
        | zero => simpa [dyPsiConstSeqAux] using hcur
        | succ k =>
          have hk : k ≤ rem := by omega
          have h1 := hrec k hk
          have hadd : n + 1 + k = n + (k + 1) := by omega
          rw [hadd] at h1
          simpa [dyPsiConstSeqAux, nxt] using h1

def dyAlphaSeqAux (n : ℕ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | p :: ps => dyScaleInt ((n + 1 : ℕ) : ℤ) (dyMul p p) :: dyAlphaSeqAux (n + 1) ps

def dyAlphaSeq (K : ℕ) : List (ℤ × ℤ) :=
  dyAlphaSeqAux 0 (dyPsiConstSeq K)

lemma dyAlphaSeq_sound (K : ℕ) :
    (dyAlphaSeq K).length = K + 1 ∧
    ∀ j ≤ K, dyContains ((dyAlphaSeq K).getD j (0, 0)) (haagerupAlphaRat j : ℝ) := by
  have hpsi := dyPsiConstSeqAux_sound K 0 (dyOfRat (1 / 2)) (by simpa [psiConstRat] using dyOfRat_sound (1 / 2))
  have haux : ∀ (l : List (ℤ × ℤ)) (n : ℕ),
      (∀ i < l.length, dyContains (l.getD i (0, 0)) (psiConstRat (n + i) : ℝ)) →
      (dyAlphaSeqAux n l).length = l.length ∧
      ∀ i < l.length, dyContains ((dyAlphaSeqAux n l).getD i (0, 0)) (haagerupAlphaRat (n + i) : ℝ) := by
    intro l
    induction l with
    | nil => intro n _; exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons p tl ih =>
      intro n h
      have hp : dyContains p (psiConstRat n : ℝ) := by simpa using h 0 (by simp)
      have htl : ∀ i < tl.length, dyContains (tl.getD i (0, 0)) (psiConstRat (n + 1 + i) : ℝ) := by
        intro i hi
        have h1 := h (i + 1) (by simp; omega)
        have hadd : n + (i + 1) = n + 1 + i := by omega
        rwa [hadd] at h1
      have ⟨hlen, hrec⟩ := ih (n + 1) htl
      refine ⟨by simp [dyAlphaSeqAux, hlen], fun i hi => ?_⟩
      cases i with
      | zero =>
        have h1 := dyScaleInt_sound ((n + 1 : ℕ) : ℤ) (dyMul_sound hp hp)
        have heq : (((n + 1 : ℕ) : ℤ) : ℝ) * ((psiConstRat n : ℝ) * (psiConstRat n : ℝ)) =
            (haagerupAlphaRat (n + 0) : ℝ) := by
          simp [haagerupAlphaRat, sq]
        rw [heq] at h1
        simpa [dyAlphaSeqAux] using h1
      | succ k =>
        have hk : k < tl.length := by simp at hi; omega
        have h1 := hrec k hk
        have hadd : n + 1 + k = n + (k + 1) := by omega
        rw [hadd] at h1
        simpa [dyAlphaSeqAux] using h1
  have hres := haux (dyPsiConstSeq K) 0 fun i hi => by
    have hle : i ≤ K := by rw [dyPsiConstSeq, hpsi.1] at hi; omega
    have h1 := hpsi.2 i hle
    simpa [dyPsiConstSeq] using h1
  refine ⟨by rw [dyAlphaSeq, hres.1, dyPsiConstSeq, hpsi.1], fun j hj => ?_⟩
  have hj' : j < (dyPsiConstSeq K).length := by rw [dyPsiConstSeq, hpsi.1]; omega
  simpa [dyAlphaSeq] using hres.2 j hj'

def dyAddScaled : ℕ → (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, _, _, _ => []
  | _, _, [], acc => acc
  | L + 1, c, h :: hs, [] => dyMul c h :: dyAddScaled L c hs []
  | L + 1, c, h :: hs, a :: as => dyAdd a (dyMul c h) :: dyAddScaled L c hs as

lemma dyAddScaled_getD : ∀ (L : ℕ) (c : ℤ × ℤ) (H acc : List (ℤ × ℤ)) (i : ℕ), i < L →
    (dyAddScaled L c H acc).getD i (0, 0) =
      dyAdd (acc.getD i (0, 0)) (if i < H.length then dyMul c (H.getD i (0, 0)) else (0, 0))
  | 0, _, _, _, _, hi => by omega
  | _ + 1, _, [], acc, i, _ => by simp [dyAddScaled, dyAdd]
  | _ + 1, c, h :: _, [], 0, _ => by simp [dyAddScaled, dyAdd]
  | _ + 1, c, h :: _, a :: _, 0, _ => by simp [dyAddScaled]
  | L + 1, c, _ :: hs, [], i + 1, hi => by
      simpa [dyAddScaled] using dyAddScaled_getD L c hs [] i (by omega)
  | L + 1, c, _ :: hs, _ :: as, i + 1, hi => by
      simpa [dyAddScaled] using dyAddScaled_getD L c hs as i (by omega)

def dyAddShifted : ℕ → ℕ → (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, _, _, _, _ => []
  | L + 1, 0, c, H, acc => dyAddScaled (L + 1) c H acc
  | L + 1, d + 1, c, H, [] => (0, 0) :: dyAddShifted L d c H []
  | L + 1, d + 1, c, H, a :: as => a :: dyAddShifted L d c H as

lemma dyAddShifted_getD : ∀ (L d : ℕ) (c : ℤ × ℤ) (H acc : List (ℤ × ℤ)) (i : ℕ), i < L →
    (dyAddShifted L d c H acc).getD i (0, 0) =
      dyAdd (acc.getD i (0, 0))
        (if i < d then (0, 0) else if i - d < H.length then dyMul c (H.getD (i - d) (0, 0)) else (0, 0))
  | 0, _, _, _, _, _, hi => by omega
  | L + 1, 0, c, H, acc, i, hi => by
      simpa [dyAddShifted] using dyAddScaled_getD (L + 1) c H acc i hi
  | _ + 1, _ + 1, _, _, [], 0, _ => by simp [dyAddShifted, dyAdd]
  | _ + 1, _ + 1, _, _, a :: _, 0, _ => by simp [dyAddShifted, dyAdd]
  | L + 1, d + 1, c, H, [], i + 1, hi => by
      simpa [dyAddShifted] using dyAddShifted_getD L d c H [] i (by omega)
  | L + 1, d + 1, c, H, _ :: as, i + 1, hi => by
      simpa [dyAddShifted] using dyAddShifted_getD L d c H as i (by omega)

def dyMulSparse (L : ℕ) (P : List (ℕ × (ℤ × ℤ))) (H : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  P.foldl (fun acc term => dyAddShifted L term.1 term.2 H acc) []

noncomputable def polyOfSparseQ (Pq : List (ℕ × ℚ)) : Polynomial ℝ :=
  (Pq.map fun t => Polynomial.C (t.2 : ℝ) * Polynomial.X ^ t.1).sum

def dySparseOfQ (Pq : List (ℕ × ℚ)) : List (ℕ × (ℤ × ℤ)) :=
  Pq.map fun t => (t.1, dyOfRat t.2)

lemma dyMulSparse_sound (L : ℕ) (Pq : List (ℕ × ℚ)) (H : List (ℤ × ℤ)) (Q : Polynomial ℝ)
    (hH : ∀ i < L, dyContains (H.getD i (0, 0)) (Q.coeff i)) :
    ∀ i < L, dyContains ((dyMulSparse L (dySparseOfQ Pq) H).getD i (0, 0))
      ((polyOfSparseQ Pq * Q).coeff i) := by
  have hfold : ∀ (l : List (ℕ × ℚ)) (acc : List (ℤ × ℤ)) (R : Polynomial ℝ),
      (∀ i < L, dyContains (acc.getD i (0, 0)) (R.coeff i)) →
      ∀ i < L, dyContains
        (((l.map fun t => (t.1, dyOfRat t.2)).foldl
            (fun a term => dyAddShifted L term.1 term.2 H a) acc).getD i (0, 0))
        ((R + polyOfSparseQ l * Q).coeff i) := by
    intro l
    induction l with
    | nil =>
      intro acc R hR i hi
      simpa [polyOfSparseQ] using hR i hi
    | cons hd tl ih =>
      intro acc R hR i hi
      rcases hd with ⟨d, c⟩
      let acc' := dyAddShifted L d (dyOfRat c) H acc
      let R' := R + (Polynomial.C (c : ℝ) * Polynomial.X ^ d) * Q
      have hR' : ∀ j < L, dyContains (acc'.getD j (0, 0)) (R'.coeff j) := by
        intro j hj
        dsimp only [acc', R']
        rw [dyAddShifted_getD L d (dyOfRat c) H acc j hj, Polynomial.coeff_add]
        refine dyAdd_sound (hR j hj) ?_
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        by_cases hjd : j < d
        · have h1 : ¬ (d ≤ j) := by omega
          simp only [hjd, h1, ↓reduceIte, mul_zero]; exact dyContains_zero
        · have h1 : d ≤ j := by omega
          simp only [hjd, h1, ↓reduceIte]
          by_cases hHlen : j - d < H.length
          · simp only [hHlen, ↓reduceIte]
            exact dyMul_sound (dyOfRat_sound c) (hH (j - d) (by omega))
          · simp only [hHlen, ↓reduceIte]
            have hH0 : H.getD (j - d) (0, 0) = (0, 0) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            have hQ0 := hH (j - d) (by omega)
            rw [hH0] at hQ0
            have hqzero : Q.coeff (j - d) = 0 := by
              unfold dyContains at hQ0
              simp only [Int.cast_zero] at hQ0
              have hS := dyScale_posR
              have : Q.coeff (j - d) * (dyScale : ℝ) = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_right hS.ne'
            rw [hqzero, mul_zero]; exact dyContains_zero
      have hres := ih acc' R' hR' i hi
      have hpoly_eq : R' + polyOfSparseQ tl * Q = R + polyOfSparseQ ((d, c) :: tl) * Q := by
        simp only [R', polyOfSparseQ, List.map_cons, List.sum_cons]; ring
      rw [← hpoly_eq]
      simpa [List.map_cons, List.foldl_cons, acc'] using hres
  intro i hi
  have h0 := hfold Pq [] 0 (fun j _ => by simpa using dyContains_zero) i hi
  simpa [dyMulSparse, dySparseOfQ] using h0

def dyRealRhoHornerAux (P : List (ℕ × (ℤ × ℤ))) : ℕ → List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | _, [], H => H
  | m, a :: rest, H =>
      let H1 := dyMulSparse m P H
      let H2 := dyMulSparse m P H1
      dyRealRhoHornerAux P (m + 1) rest (a :: H2)

def dyRealRhoCoeffs (K : ℕ) (Pq : List (ℕ × ℚ)) : List (ℤ × ℤ) :=
  let P := dySparseOfQ Pq
  match (dyAlphaSeq K).reverse with
  | [] => []
  | aK :: rest =>
      let H := dyRealRhoHornerAux P 1 rest [aK]
      dyMulSparse (K + 1) P H

theorem dyRealRhoCoeffs_sound (K : ℕ) (Pq : List (ℕ × ℚ)) :
    ∀ n ≤ K, dyContains ((dyRealRhoCoeffs K Pq).getD n (0, 0))
      (((realRhoPoly (polyOfSparseQ Pq) K).coeff n) / Real.pi) := by
  let Pr : Polynomial ℝ := polyOfSparseQ Pq
  let Qr : Polynomial ℝ := Polynomial.X * Pr ^ 2
  have hα := dyAlphaSeq_sound K
  let αRev := (dyAlphaSeq K).reverse
  have hαRev_len : αRev.length = K + 1 := by simp [αRev, hα.1]
  have hαRev_get : ∀ i ≤ K, dyContains (αRev.getD i (0, 0)) (haagerupAlphaRat (K - i) : ℝ) := by
    intro i hi
    have hlt : i < (dyAlphaSeq K).length := by omega
    have hget : αRev.getD i (0, 0) = (dyAlphaSeq K).getD (K - i) (0, 0) := by
      have h1 : i < αRev.length := by omega
      have h2 : K - i < (dyAlphaSeq K).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      simp only [αRev, List.getElem_reverse]
      congr 1; omega
    rw [hget]
    exact hα.2 (K - i) (by omega)
  let S : ℕ → Polynomial ℝ := fun k =>
    ∑ r ∈ Finset.range (K + 1 - k), Polynomial.C (haagerupAlphaRat (k + r) : ℝ) * Qr ^ r
  have hS_step : ∀ k : ℕ, k < K →
      S k = Polynomial.C (haagerupAlphaRat k : ℝ) + Qr * S (k + 1) := by
    intro k hk
    dsimp only [S]
    have hrange : K + 1 - k = (K + 1 - (k + 1)) + 1 := by omega
    rw [hrange, Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hadd : k + (r + 1) = k + 1 + r := by omega
    rw [hadd, pow_succ']; ring
  have hloop : ∀ (rest : List (ℤ × ℤ)) (m : ℕ) (H : List (ℤ × ℤ)),
      m + rest.length = K + 1 →
      1 ≤ m →
      (∀ t < rest.length, dyContains (rest.getD t (0, 0)) (haagerupAlphaRat (K - m - t) : ℝ)) →
      (∀ i < m, dyContains (H.getD i (0, 0)) ((S (K + 1 - m)).coeff i)) →
      ∀ i < K + 1, dyContains ((dyRealRhoHornerAux (dySparseOfQ Pq) m rest H).getD i (0, 0))
        ((S 0).coeff i) := by
    intro rest
    induction rest with
    | nil =>
      intro m H hm _ _ hH i hi
      have hmK : m = K + 1 := by simp at hm; omega
      subst hmK
      have h0 : K + 1 - (K + 1) = 0 := by omega
      rw [h0] at hH
      simpa [dyRealRhoHornerAux] using hH i hi
    | cons a tl ih =>
      intro m H hm hm1 hrest hH i hi
      have ha : dyContains a (haagerupAlphaRat (K - m) : ℝ) := by
        simpa using hrest 0 (by simp)
      let H1 := dyMulSparse m (dySparseOfQ Pq) H
      let H2 := dyMulSparse m (dySparseOfQ Pq) H1
      have hH1 : ∀ j < m, dyContains (H1.getD j (0, 0)) ((Pr * S (K + 1 - m)).coeff j) :=
        dyMulSparse_sound m Pq H (S (K + 1 - m)) hH
      have hH2 : ∀ j < m, dyContains (H2.getD j (0, 0)) ((Pr * (Pr * S (K + 1 - m))).coeff j) :=
        dyMulSparse_sound m Pq H1 (Pr * S (K + 1 - m)) hH1
      have hnext : ∀ j < m + 1, dyContains ((a :: H2).getD j (0, 0)) ((S (K + 1 - (m + 1))).coeff j) := by
        intro j hj
        simp only [List.length_cons] at hm
        have hltK : K - m < K := by omega
        have hk_eq : K + 1 - (m + 1) = K - m := by omega
        have hk1_eq : K - m + 1 = K + 1 - m := by omega
        rw [hk_eq, hS_step (K - m) hltK, hk1_eq]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
            Qr, mul_assoc, Polynomial.coeff_X_mul_zero, add_zero]
          exact ha
        | succ r =>
          simp only [List.getD_cons_succ, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
            Qr, mul_assoc, Polynomial.coeff_X_mul]
          have hsq : Pr ^ 2 * S (K + 1 - m) = Pr * (Pr * S (K + 1 - m)) := by ring
          rw [hsq]
          exact hH2 r (by omega)
      have htl : ∀ t < tl.length, dyContains (tl.getD t (0, 0)) (haagerupAlphaRat (K - (m + 1) - t) : ℝ) := by
        intro t ht
        have h1 := hrest (t + 1) (by simp; omega)
        have hsub : K - m - (t + 1) = K - (m + 1) - t := by omega
        rwa [hsub] at h1
      exact ih (m + 1) (a :: H2) (by simp at hm ⊢; omega) (by omega) htl hnext i hi
  cases hrev : αRev with
  | nil => exfalso; rw [hrev] at hαRev_len; simp at hαRev_len
  | cons aK rest =>
    have hrest_len : 1 + rest.length = K + 1 := by
      rw [hrev] at hαRev_len; simp at hαRev_len; omega
    have haK : dyContains aK (haagerupAlphaRat K : ℝ) := by
      have h0 := hαRev_get 0 (Nat.zero_le K)
      simpa [hrev] using h0
    have hrest_ok : ∀ t < rest.length, dyContains (rest.getD t (0, 0)) (haagerupAlphaRat (K - 1 - t) : ℝ) := by
      intro t ht
      have h1 := hαRev_get (t + 1) (by omega)
      have hsub : K - (t + 1) = K - 1 - t := by omega
      rw [hsub] at h1
      simpa [hrev] using h1
    have hbase : ∀ i < 1, dyContains ([aK].getD i (0, 0)) ((S (K + 1 - 1)).coeff i) := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hSK : S (K + 1 - 1) = Polynomial.C (haagerupAlphaRat K : ℝ) := by
        dsimp only [S]
        have h1 : K + 1 - (K + 1 - 1) = 1 := by omega
        have h2 : K + 1 - 1 = K := by omega
        rw [h1, h2, Finset.sum_range_one]; simp
      rw [hSK, Polynomial.coeff_C_zero]
      simpa using haK
    have hH_all := hloop rest 1 [aK] hrest_len le_rfl hrest_ok hbase
    have hfinal := dyMulSparse_sound (K + 1) Pq (dyRealRhoHornerAux (dySparseOfQ Pq) 1 rest [aK]) (S 0) hH_all
    intro n hn
    have hres := hfinal n (by omega)
    have hpoly_eq : realRhoPoly Pr K = Polynomial.C Real.pi * (Pr * S 0) := by
      unfold realRhoPoly
      dsimp only [S, Qr]
      rw [Nat.sub_zero, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [haagerupAlpha, map_mul, zero_add]; ring
    have hcoeff_div : ((realRhoPoly Pr K).coeff n) / Real.pi = (Pr * S 0).coeff n := by
      rw [hpoly_eq, Polynomial.coeff_C_mul, mul_div_cancel_left₀ _ Real.pi_pos.ne']
    rw [hcoeff_div]
    simpa [dyRealRhoCoeffs, αRev, hrev] using hres

end ComplexGrothendieckUB
