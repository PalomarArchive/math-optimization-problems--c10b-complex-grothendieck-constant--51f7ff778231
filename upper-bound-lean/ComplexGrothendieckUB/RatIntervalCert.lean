module

public import ComplexGrothendieckUB.CauchyEstimate
public import ComplexGrothendieckUB.ZeroQuadBranch
public import ComplexGrothendieckUB.DiskInterval
public import Mathlib.Analysis.Real.Pi.Bounds


@[expose] public section

namespace ComplexGrothendieckUB

open Real Complex MeasureTheory Filter Topology Polynomial


def ivlContains (I : ℚ × ℚ) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

def ivlAdd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)

def ivlSub (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.2, a.2 - b.1)

def ivlScale (c : ℚ) (a : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

def ivlSq (a : ℚ × ℚ) : ℚ × ℚ :=
  let s1 := a.1 * a.1
  let s2 := a.2 * a.2
  (if a.1 ≤ 0 ∧ 0 ≤ a.2 then 0 else min s1 s2, max s1 s2)

def ivlSqNonneg (a : ℚ × ℚ) : ℚ × ℚ :=
  (if 0 ≤ a.1 then a.1 * a.1 else 0, a.2 * a.2)

def ivlMulNonneg (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1 * b.1, a.2 * b.2)

def ivlPow64 (a : ℚ × ℚ) : ℚ × ℚ :=
  let a2 := ivlSqNonneg a
  let a4 := ivlSqNonneg a2
  let a8 := ivlSqNonneg a4
  let a16 := ivlSqNonneg a8
  let a32 := ivlSqNonneg a16
  ivlSqNonneg a32

lemma ivlContains_const (q : ℚ) : ivlContains (q, q) (q : ℝ) := ⟨le_refl _, le_refl _⟩

lemma ivlAdd_sound {a b : ℚ × ℚ} {x y : ℝ} (ha : ivlContains a x) (hb : ivlContains b y) :
    ivlContains (ivlAdd a b) (x + y) := by
  unfold ivlContains ivlAdd at *; push_cast; exact ⟨by linarith, by linarith⟩

lemma ivlSub_sound {a b : ℚ × ℚ} {x y : ℝ} (ha : ivlContains a x) (hb : ivlContains b y) :
    ivlContains (ivlSub a b) (x - y) := by
  unfold ivlContains ivlSub at *; push_cast; exact ⟨by linarith, by linarith⟩

lemma ivlScale_sound (c : ℚ) {a : ℚ × ℚ} {x : ℝ} (ha : ivlContains a x) :
    ivlContains (ivlScale c a) ((c : ℝ) * x) := by
  unfold ivlContains ivlScale at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := Rat.cast_nonneg.mpr hc
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left ha.1 hcR, mul_le_mul_of_nonneg_left ha.2 hcR⟩
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := le_of_not_ge hc
      exact_mod_cast this
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left ha.2 hcR, mul_le_mul_of_nonpos_left ha.1 hcR⟩

lemma ivlSq_sound {a : ℚ × ℚ} {x : ℝ} (ha : ivlContains a x) :
    ivlContains (ivlSq a) (x ^ 2) := by
  unfold ivlContains ivlSq at *
  dsimp only
  constructor
  · split_ifs with h0
    · push_cast; exact sq_nonneg x
    · push_cast
      rcases le_or_gt (0 : ℝ) x with hx | hx
      · have ha1 : (0 : ℝ) ≤ (a.1 : ℝ) := by
          by_contra hlt; push Not at hlt
          have h1 : a.1 ≤ 0 := by exact_mod_cast hlt.le
          have h2 : 0 ≤ a.2 := by exact_mod_cast (hx.trans ha.2)
          exact h0 ⟨h1, h2⟩
        exact (min_le_left _ _).trans (by nlinarith)
      · have ha2 : (a.2 : ℝ) ≤ 0 := by
          by_contra hgt; push Not at hgt
          have h1 : a.1 ≤ 0 := by exact_mod_cast (ha.1.trans hx.le)
          have h2 : 0 ≤ a.2 := by exact_mod_cast hgt.le
          exact h0 ⟨h1, h2⟩
        exact (min_le_right _ _).trans (by nlinarith)
  · push_cast
    rcases le_or_gt (0 : ℝ) x with hx | hx
    · exact (by nlinarith : x ^ 2 ≤ (a.2 : ℝ) * (a.2 : ℝ)).trans (le_max_right _ _)
    · exact (by nlinarith : x ^ 2 ≤ (a.1 : ℝ) * (a.1 : ℝ)).trans (le_max_left _ _)

lemma ivlSqNonneg_sound {a : ℚ × ℚ} {x : ℝ} (hx : 0 ≤ x) (ha : ivlContains a x) :
    ivlContains (ivlSqNonneg a) (x ^ 2) := by
  unfold ivlContains ivlSqNonneg at *
  dsimp only
  constructor
  · split_ifs with h1
    · have ha1 : (0 : ℝ) ≤ (a.1 : ℝ) := Rat.cast_nonneg.mpr h1
      push_cast; nlinarith
    · push_cast; exact sq_nonneg x
  · push_cast; nlinarith

lemma ivlMulNonneg_sound {a b : ℚ × ℚ} {x y : ℝ}
    (ha1 : 0 ≤ a.1) (hb1 : 0 ≤ b.1) (ha : ivlContains a x) (hb : ivlContains b y) :
    ivlContains (ivlMulNonneg a b) (x * y) := by
  unfold ivlContains ivlMulNonneg at *
  have ha1R : (0 : ℝ) ≤ (a.1 : ℝ) := Rat.cast_nonneg.mpr ha1
  have hb1R : (0 : ℝ) ≤ (b.1 : ℝ) := Rat.cast_nonneg.mpr hb1
  push_cast
  exact ⟨mul_le_mul ha.1 hb.1 hb1R (ha1R.trans ha.1),
    mul_le_mul ha.2 hb.2 (hb1R.trans hb.1) (ha1R.trans (ha.1.trans ha.2))⟩

lemma ivlPow64_sound {a : ℚ × ℚ} {x : ℝ} (hx : 0 ≤ x) (ha : ivlContains a x) :
    ivlContains (ivlPow64 a) (x ^ 64) := by
  unfold ivlPow64
  have h2 := ivlSqNonneg_sound hx ha
  have h4 := ivlSqNonneg_sound (sq_nonneg x) h2
  have h8 := ivlSqNonneg_sound (sq_nonneg _) h4
  have h16 := ivlSqNonneg_sound (sq_nonneg _) h8
  have h32 := ivlSqNonneg_sound (sq_nonneg _) h16
  have h64 := ivlSqNonneg_sound (sq_nonneg _) h32
  have heq : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 64 := by ring
  rwa [heq] at h64


def piLoQ : ℚ := 3141592653589793 / 1000000000000000
def piHiQ : ℚ := 3141592653589794 / 1000000000000000
def sqrtPiLoQ : ℚ := 1772453850905515 / 1000000000000000
def sqrtPiHiQ : ℚ := 1772453850905517 / 1000000000000000

theorem pi_ivl_contains : ivlContains (piLoQ, piHiQ) Real.pi := by
  unfold ivlContains piLoQ piHiQ
  have hgt := Real.pi_gt_d20
  have hlt := Real.pi_lt_d20
  push_cast
  exact ⟨by linarith, by linarith⟩

theorem sqrtPi_ivl_contains : ivlContains (sqrtPiLoQ, sqrtPiHiQ) (Real.sqrt Real.pi) := by
  unfold ivlContains sqrtPiLoQ sqrtPiHiQ
  have hpi := pi_ivl_contains
  unfold ivlContains piLoQ piHiQ at hpi
  push_cast at hpi ⊢
  constructor
  · have hnum : ((1772453850905515 : ℝ) / 1000000000000000) ^ 2 ≤ 3141592653589793 / 1000000000000000 := by
      norm_num
    have hsq : ((1772453850905515 : ℝ) / 1000000000000000) ^ 2 ≤ Real.pi := hnum.trans hpi.1
    have hnn : (0 : ℝ) ≤ 1772453850905515 / 1000000000000000 := by norm_num
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn] at this
  · have hnum : (3141592653589794 : ℝ) / 1000000000000000 ≤ ((1772453850905517 : ℝ) / 1000000000000000) ^ 2 := by
      norm_num
    have hsq : Real.pi ≤ ((1772453850905517 : ℝ) / 1000000000000000) ^ 2 := hpi.2.trans hnum
    have hnn : (0 : ℝ) ≤ 1772453850905517 / 1000000000000000 := by norm_num
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn] at this


private lemma step_nonneg_Ici (f g : ℝ → ℝ)
    (hfg : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (hf0 : 0 ≤ f 0) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hfg z).continuousAt.continuousWithinAt)
      (fun z _ => (hfg z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hfg z).deriv]; exact hg z (le_of_lt (by simpa using hz)))
  exact hf0.trans (hm (le_refl 0) hx hx)

def cosTaylorQ (m : ℕ) (x : ℚ) : ℚ :=
  match m with
  | 0 => 1
  | 1 => 1 - x ^ 2 / 2
  | 2 => 1 - x ^ 2 / 2 + x ^ 4 / 24
  | 3 => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
  | 4 => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
  | 5 => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800
  | 6 => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600
  | 7 => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200
  | _ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000

private lemma cos_sin_taylor_alternating : ∀ n : ℕ,
    (∀ x : ℝ, 0 ≤ x →
      0 ≤ (∑ j ∈ Finset.range (2 * n + 1), ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) - Real.cos x) ∧
    (∀ x : ℝ, 0 ≤ x →
      0 ≤ (∑ j ∈ Finset.range (2 * n + 1), ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) - Real.sin x) ∧
    (∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.cos x - (∑ j ∈ Finset.range (2 * n + 2), ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ))) ∧
    (∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.sin x - (∑ j ∈ Finset.range (2 * n + 2), ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))) := by
  have hd_cos_sum : ∀ (M : ℕ) (x : ℝ),
      HasDerivAt (fun z : ℝ => ∑ j ∈ Finset.range (M + 1), ((-1 : ℝ) ^ j) * z ^ (2 * j) / (Nat.factorial (2 * j) : ℝ))
        (-(∑ j ∈ Finset.range M, ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))) x := by
    intro M x
    have hsum : HasDerivAt
        (fun z : ℝ => ∑ j ∈ Finset.range (M + 1), ((-1 : ℝ) ^ j) * z ^ (2 * j) / (Nat.factorial (2 * j) : ℝ))
        (∑ j ∈ Finset.range (M + 1), ((-1 : ℝ) ^ j) * (((2 * j : ℕ) : ℝ) * x ^ (2 * j - 1)) / (Nat.factorial (2 * j) : ℝ)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (((hasDerivAt_pow (2 * j) x).const_mul ((-1 : ℝ) ^ j)).div_const _)
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [mul_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac : (Nat.factorial (2 * (j + 1)) : ℝ) = ((2 * (j + 1) : ℕ) : ℝ) * (Nat.factorial (2 * j + 1) : ℝ) := by
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub, hfac, pow_succ]
    have hne1 : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial (2 * j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2]
    ring
  have hd_sin_sum : ∀ (M : ℕ) (x : ℝ),
      HasDerivAt (fun z : ℝ => ∑ j ∈ Finset.range M, ((-1 : ℝ) ^ j) * z ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))
        (∑ j ∈ Finset.range M, ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) x := by
    intro M x
    have hsum : HasDerivAt
        (fun z : ℝ => ∑ j ∈ Finset.range M, ((-1 : ℝ) ^ j) * z ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))
        (∑ j ∈ Finset.range M, ((-1 : ℝ) ^ j) * (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1 - 1)) / (Nat.factorial (2 * j + 1) : ℝ)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (((hasDerivAt_pow (2 * j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const _)
    convert hsum using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac : (Nat.factorial (2 * j + 1) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * (Nat.factorial (2 * j) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Nat.add_sub_cancel, hfac]
    have hne1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial (2 * j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2]
  have hcos_at0 : ∀ M : ℕ, (∑ j ∈ Finset.range (M + 1), ((-1 : ℝ) ^ j) * (0 : ℝ) ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) = 1 := by
    intro M
    rw [Finset.sum_range_succ']
    simp
  have hsin_at0 : ∀ M : ℕ, (∑ j ∈ Finset.range M, ((-1 : ℝ) ^ j) * (0 : ℝ) ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) = 0 := by
    intro M
    refine Finset.sum_eq_zero fun j _ => by simp
  intro n
  induction n with
  | zero =>
    have hc0 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ (∑ j ∈ Finset.range 1, ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) - Real.cos x := by
      intro x _; simp [Real.cos_le_one]
    have hs0 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ (∑ j ∈ Finset.range 1, ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) - Real.sin x := by
      refine step_nonneg_Ici _ _ (fun x => (hd_sin_sum 1 x).sub (Real.hasDerivAt_sin x)) hc0 ?_
      rw [hsin_at0, Real.sin_zero]; norm_num
    have hc1 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ Real.cos x - (∑ j ∈ Finset.range 2, ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) := by
      refine step_nonneg_Ici _ _ (fun x => by
        have h := (Real.hasDerivAt_cos x).sub (hd_cos_sum 1 x)
        convert h using 1; ring) hs0 ?_
      rw [hcos_at0 1, Real.cos_zero]; norm_num
    have hs1 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ Real.sin x - (∑ j ∈ Finset.range 2, ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) := by
      refine step_nonneg_Ici _ _ (fun x => (Real.hasDerivAt_sin x).sub (hd_sin_sum 2 x)) hc1 ?_
      rw [hsin_at0, Real.sin_zero]; norm_num
    exact ⟨hc0, hs0, hc1, hs1⟩
  | succ k ih =>
    have hc0 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ (∑ j ∈ Finset.range (2 * (k + 1) + 1), ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) - Real.cos x := by
      refine step_nonneg_Ici _ _ (fun x => by
        have h := (hd_cos_sum (2 * k + 2) x).sub (Real.hasDerivAt_cos x)
        convert h using 1; ring) ih.2.2.2 ?_
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, hcos_at0, Real.cos_zero]; norm_num
    have hs0 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ (∑ j ∈ Finset.range (2 * (k + 1) + 1), ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) - Real.sin x := by
      refine step_nonneg_Ici _ _ (fun x => (hd_sin_sum (2 * (k + 1) + 1) x).sub (Real.hasDerivAt_sin x)) hc0 ?_
      rw [hsin_at0, Real.sin_zero]; norm_num
    have hc1 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ Real.cos x - (∑ j ∈ Finset.range (2 * (k + 1) + 2), ((-1 : ℝ) ^ j) * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) := by
      refine step_nonneg_Ici _ _ (fun x => by
        have h := (Real.hasDerivAt_cos x).sub (hd_cos_sum (2 * (k + 1) + 1) x)
        convert h using 1; ring) hs0 ?_
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, hcos_at0, Real.cos_zero]; norm_num
    have hs1 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ Real.sin x - (∑ j ∈ Finset.range (2 * (k + 1) + 2), ((-1 : ℝ) ^ j) * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) := by
      refine step_nonneg_Ici _ _ (fun x => (Real.hasDerivAt_sin x).sub (hd_sin_sum (2 * (k + 1) + 2) x)) hc1 ?_
      rw [hsin_at0, Real.sin_zero]; norm_num
    exact ⟨hc0, hs0, hc1, hs1⟩

theorem cos_ge_taylor14 (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h := (cos_sin_taylor_alternating 3).2.2.1 |x| (abs_nonneg x)
  rw [Real.cos_abs] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [show ∀ k : ℕ, |x| ^ (2 * k) = x ^ (2 * k) from fun k => by rw [pow_mul, sq_abs, ← pow_mul]] at h
  norm_num [Nat.factorial] at h
  linarith

theorem cos_le_taylor16 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 := by
  have h := (cos_sin_taylor_alternating 4).1 |x| (abs_nonneg x)
  rw [Real.cos_abs] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [show ∀ k : ℕ, |x| ^ (2 * k) = x ^ (2 * k) from fun k => by rw [pow_mul, sq_abs, ← pow_mul]] at h
  norm_num [Nat.factorial] at h
  linarith

def cosIvlAt (k : ℕ) (a b : ℚ) (q : ℤ) : ℚ × ℚ :=
  let m := (a + b) / 2
  let h := (b - a) / 2
  let km := (k : ℚ) * m
  let rIvl := ivlSub (km, km) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))
  let s1 := ivlSq rIvl
  let s2 := ivlSqNonneg s1
  let s3 := ivlMulNonneg s1 s2
  let s4 := ivlSqNonneg s2
  let s5 := ivlMulNonneg s1 s4
  let s6 := ivlMulNonneg s2 s4
  let s7 := ivlMulNonneg s3 s4
  let s8 := ivlSqNonneg s4
  let base :=
    ivlAdd (1, 1)
    (ivlAdd (ivlScale (-1 / 2) s1)
    (ivlAdd (ivlScale (1 / 24) s2)
    (ivlAdd (ivlScale (-1 / 720) s3)
    (ivlAdd (ivlScale (1 / 40320) s4)
    (ivlAdd (ivlScale (-1 / 3628800) s5)
    (ivlAdd (ivlScale (1 / 479001600) s6)
      (ivlScale (-1 / 87178291200) s7)))))))
  let lo := base.1 - (k : ℚ) * h
  let hi := base.2 + s8.2 / 20922789888000 + (k : ℚ) * h
  (max (-1) lo, min 1 hi)

theorem cosIvlAt_sound (k : ℕ) {a b : ℚ} (_hab : a ≤ b) (q : ℤ) {θ : ℝ}
    (hθ : (a : ℝ) ≤ θ ∧ θ ≤ (b : ℝ)) :
    ivlContains (cosIvlAt k a b q) (Real.cos ((k : ℝ) * θ)) := by
  let m : ℚ := (a + b) / 2
  let h : ℚ := (b - a) / 2
  let r : ℝ := (k : ℝ) * (m : ℝ) - (2 * (q : ℝ)) * Real.pi
  have hcos_shift : Real.cos ((k : ℝ) * (m : ℝ)) = Real.cos r := by
    have hr : (k : ℝ) * (m : ℝ) = r + (q : ℤ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [hr, Real.cos_add_int_mul_two_pi]
  have hr_ivl : ivlContains (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))) r := by
    have h1 := ivlSub_sound (ivlContains_const ((k : ℚ) * m))
      (ivlScale_sound (2 * (q : ℚ)) pi_ivl_contains)
    simpa [r] using h1
  have hs1 := ivlSq_sound hr_ivl
  have hs1_nn : 0 ≤ (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))).1 := by
    unfold ivlSq; dsimp only; split_ifs
    · exact le_refl 0
    · exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hsqnn : ∀ I : ℚ × ℚ, 0 ≤ (ivlSqNonneg I).1 := by
    intro I; unfold ivlSqNonneg; dsimp only; split_ifs
    · exact mul_self_nonneg _
    · exact le_refl 0
  have hs2 := ivlSqNonneg_sound (sq_nonneg r) hs1
  have hs2_nn : 0 ≤ (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))).1 :=
    hsqnn _
  have hs3 := ivlMulNonneg_sound hs1_nn hs2_nn hs1 hs2
  have hs3_nn : 0 ≤ (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
      (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))).1 :=
    mul_nonneg hs1_nn hs2_nn
  have hs4 := ivlSqNonneg_sound (by positivity : 0 ≤ (r ^ 2) ^ 2) hs2
  have hs4_nn : 0 ≤ (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m)
      (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))).1 := hsqnn _
  have hs5 := ivlMulNonneg_sound hs1_nn hs4_nn hs1 hs4
  have hs6 := ivlMulNonneg_sound hs2_nn hs4_nn hs2 hs4
  have hs7 := ivlMulNonneg_sound hs3_nn hs4_nn hs3 hs4
  have hs8 := ivlSqNonneg_sound (by positivity : 0 ≤ ((r ^ 2) ^ 2) ^ 2) hs4
  have hbase :=
    ivlAdd_sound (ivlContains_const 1)
    (ivlAdd_sound (ivlScale_sound (-1 / 2) hs1)
    (ivlAdd_sound (ivlScale_sound (1 / 24) hs2)
    (ivlAdd_sound (ivlScale_sound (-1 / 720) hs3)
    (ivlAdd_sound (ivlScale_sound (1 / 40320) hs4)
    (ivlAdd_sound (ivlScale_sound (-1 / 3628800) hs5)
    (ivlAdd_sound (ivlScale_sound (1 / 479001600) hs6)
      (ivlScale_sound (-1 / 87178291200) hs7)))))))
  have hbase_val :
      ((1 : ℚ) : ℝ) + (((-1 / 2 : ℚ) : ℝ) * r ^ 2 + (((1 / 24 : ℚ) : ℝ) * (r ^ 2) ^ 2 +
      (((-1 / 720 : ℚ) : ℝ) * (r ^ 2 * (r ^ 2) ^ 2) + (((1 / 40320 : ℚ) : ℝ) * ((r ^ 2) ^ 2) ^ 2 +
      (((-1 / 3628800 : ℚ) : ℝ) * (r ^ 2 * ((r ^ 2) ^ 2) ^ 2) +
      (((1 / 479001600 : ℚ) : ℝ) * ((r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2) +
      ((-1 / 87178291200 : ℚ) : ℝ) * (r ^ 2 * (r ^ 2) ^ 2 * ((r ^ 2) ^ 2) ^ 2))))))) =
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
      r ^ 12 / 479001600 - r ^ 14 / 87178291200 := by
    push_cast; ring
  have hr16 : (((r ^ 2) ^ 2) ^ 2) ^ 2 = r ^ 16 := by ring
  have hlip : |Real.cos ((k : ℝ) * θ) - Real.cos ((k : ℝ) * (m : ℝ))| ≤ (k : ℝ) * (h : ℝ) := by
    have h1 := Real.abs_cos_sub_cos_le ((k : ℝ) * θ) ((k : ℝ) * (m : ℝ))
    have h2 : |(k : ℝ) * θ - (k : ℝ) * (m : ℝ)| = (k : ℝ) * |θ - (m : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have h3 : |θ - (m : ℝ)| ≤ (h : ℝ) := by
      rw [abs_le]; dsimp only [m, h]; push_cast; constructor <;> linarith
    calc |Real.cos ((k : ℝ) * θ) - Real.cos ((k : ℝ) * (m : ℝ))|
        ≤ |(k : ℝ) * θ - (k : ℝ) * (m : ℝ)| := h1
      _ = (k : ℝ) * |θ - (m : ℝ)| := h2
      _ ≤ (k : ℝ) * (h : ℝ) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  unfold ivlContains cosIvlAt
  dsimp only
  rw [abs_le] at hlip
  rw [hcos_shift] at hlip
  have hcr_lo := cos_ge_taylor14 r
  have hcr_hi := cos_le_taylor16 r
  have hs8_hi : r ^ 16 ≤ (ivlSqNonneg (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m)
      (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))).2 := by
    rw [← hr16]; exact hs8.2
  have hbase1 : (ivlAdd (1, 1)
    (ivlAdd (ivlScale (-1 / 2) (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))
    (ivlAdd (ivlScale (1 / 24) (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))
    (ivlAdd (ivlScale (-1 / 720) (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
      (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))))
    (ivlAdd (ivlScale (1 / 40320) (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))))
    (ivlAdd (ivlScale (-1 / 3628800) (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
      (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))))
    (ivlAdd (ivlScale (1 / 479001600) (ivlMulNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))
      (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))))
      (ivlScale (-1 / 87178291200) (ivlMulNonneg (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
        (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))
        (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))))))))))).1 ≤
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
      r ^ 12 / 479001600 - r ^ 14 / 87178291200 := by
    rw [← hbase_val]; exact hbase.1
  have hbase2 : 1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 - r ^ 10 / 3628800 +
      r ^ 12 / 479001600 - r ^ 14 / 87178291200 ≤
    (ivlAdd (1, 1)
    (ivlAdd (ivlScale (-1 / 2) (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))
    (ivlAdd (ivlScale (1 / 24) (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))
    (ivlAdd (ivlScale (-1 / 720) (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
      (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))))
    (ivlAdd (ivlScale (1 / 40320) (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))))
    (ivlAdd (ivlScale (-1 / 3628800) (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
      (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))))
    (ivlAdd (ivlScale (1 / 479001600) (ivlMulNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ)))))
      (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))))
      (ivlScale (-1 / 87178291200) (ivlMulNonneg (ivlMulNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))
        (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))
        (ivlSqNonneg (ivlSqNonneg (ivlSq (ivlSub ((k : ℚ) * m, (k : ℚ) * m) (ivlScale (2 * (q : ℚ)) (piLoQ, piHiQ))))))))))))))).2 := by
    rw [← hbase_val]; exact hbase.2
  dsimp only [m, h] at hbase1 hbase2 hlip hs8_hi
  push_cast at hlip ⊢
  constructor
  · exact max_le (Real.neg_one_le_cos _) (by linarith [hbase1, hlip.1, hcr_lo])
  · exact le_min (Real.cos_le_one _) (by linarith [hbase2, hlip.2, hcr_hi, hs8_hi])


theorem exp_neg_le_inv_pow64 {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ (1 + v / 64)⁻¹ ^ 64 := by
  have h1 : 1 + v / 64 ≤ Real.exp (v / 64) := by linarith [Real.add_one_le_exp (v / 64)]
  have hpos : 0 < 1 + v / 64 := by linarith
  have h64 : (1 + v / 64) ^ 64 ≤ Real.exp v := by
    calc (1 + v / 64) ^ 64 ≤ (Real.exp (v / 64)) ^ 64 := pow_le_pow_left₀ hpos.le h1 64
      _ = Real.exp (64 * (v / 64)) := (Real.exp_nat_mul (v / 64) 64).symm
      _ = Real.exp v := by congr 1; ring
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (pow_pos hpos 64) h64

theorem antitoneOn_pow_mul_exp_neg_24 (m : ℕ) (hm : m ≤ 5) {lam : ℝ} (hlam : 1 / 16 ≤ lam) :
    AntitoneOn (fun t : ℝ => t ^ m * Real.exp (-lam * t ^ 2)) (Set.Ici 24) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 24) ?_ ?_ ?_
  · fun_prop
  · exact (fun t _ => ((hasDerivAt_pow m t).mul
      (((hasDerivAt_pow 2 t).const_mul (-lam)).exp)).differentiableAt.differentiableWithinAt)
  · intro t ht
    have ht24 : 24 < t := by simpa using ht
    have hd : HasDerivAt (fun x : ℝ => x ^ m * Real.exp (-lam * x ^ 2))
        (((m : ℝ) * t ^ (m - 1)) * Real.exp (-lam * t ^ 2) +
          t ^ m * (Real.exp (-lam * t ^ 2) * (-lam * (2 * t)))) t := by
      have h1 := hasDerivAt_pow m t
      have h2 := ((hasDerivAt_pow 2 t).const_mul (-lam)).exp
      convert h1.mul h2 using 1
      simp only [Nat.cast_ofNat]; ring
    rw [hd.deriv]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
      have hexp := Real.exp_pos (-lam * t ^ 2)
      have hneg : -lam * (2 * t) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hexp.le hneg
    | succ k =>
      have hfac : (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) * Real.exp (-lam * t ^ 2) +
          t ^ (k + 1) * (Real.exp (-lam * t ^ 2) * (-lam * (2 * t))) =
          t ^ k * Real.exp (-lam * t ^ 2) * (((k + 1 : ℕ) : ℝ) - 2 * lam * t ^ 2) := by
        rw [Nat.add_sub_cancel, pow_succ]; ring
      rw [hfac]
      have hm5 : ((k + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hm
      have hneg : ((k + 1 : ℕ) : ℝ) - 2 * lam * t ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg

theorem pow_mul_exp_neg_le_24 (m : ℕ) (hm : m ≤ 5) {lam t : ℝ} (hlam : 1 / 16 ≤ lam) (ht : 24 ≤ t) :
    t ^ m * Real.exp (-lam * t ^ 2) ≤ 24 ^ m * (1 + 9 * lam)⁻¹ ^ 64 := by
  have h1 : t ^ m * Real.exp (-lam * t ^ 2) ≤ 24 ^ m * Real.exp (-lam * 24 ^ 2) :=
    antitoneOn_pow_mul_exp_neg_24 m hm hlam (le_refl 24) ht ht
  have h2 : Real.exp (-lam * 24 ^ 2) ≤ (1 + 9 * lam)⁻¹ ^ 64 := by
    have heq : -lam * 24 ^ 2 = -(lam * 576) := by ring
    have heq2 : 1 + lam * 576 / 64 = 1 + 9 * lam := by ring
    rw [heq, ← heq2]
    exact exp_neg_le_inv_pow64 (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end ComplexGrothendieckUB
