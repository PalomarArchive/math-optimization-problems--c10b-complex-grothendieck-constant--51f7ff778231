module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import ComplexGrothendieckUB.GrothendieckCore


@[expose] public section

namespace ComplexGrothendieckUB

open Real

private lemma step_up_Ici (f g : ℝ → ℝ)
    (hfg : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (hf0 : 0 ≤ f 0) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hfg z).continuousAt.continuousWithinAt)
      (fun z _ => (hfg z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hfg z).deriv]; exact hg z (le_of_lt (by simpa using hz)))
  exact hf0.trans (hm (le_refl 0) hx hx)

private lemma hasDerivAt_exp_neg (x : ℝ) : HasDerivAt (fun z => Real.exp (-z)) (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hfun : (Real.exp ∘ Neg.neg) = fun z => Real.exp (-z) := rfl
  rw [hfun] at h
  simpa using h

private lemma exp_neg_taylor_chain :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - Real.exp (-x)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040)) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 - x ≤ Real.exp (-x) := fun x _ => by
    have := Real.add_one_le_exp (-x); linarith
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) := by
    refine step_up_Ici _ (fun x => Real.exp (-x) - (1 - x)) ?_ (fun x hx => by linarith [h1 x hx]) (by norm_num)
    intro x
    have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + x) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)
      change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) _ x at h
      convert h using 1; ring
    have hd := hd1.sub (hasDerivAt_exp_neg x)
    change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - Real.exp (-z)) _ x at hd
    convert hd using 1; ring
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
    refine step_up_Ici _ (fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x)) ?_ h2 (by norm_num)
    intro x
    have hd2 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)
      change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6) _ x at h
      convert h using 1; ring
    have hd := (hasDerivAt_exp_neg x).sub hd2
    change HasDerivAt (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6)) _ x at hd
    convert hd using 1; ring
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x) := by
    refine step_up_Ici _ (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) ?_ h3 (by norm_num)
    intro x
    have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24)
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6) x := by
      have h := ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)
      change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24) _ x at h
      convert h using 1; ring
    have hd := hd1.sub (hasDerivAt_exp_neg x)
    change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - Real.exp (-z)) _ x at hd
    convert hd using 1; ring
  have h5 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) := by
    refine step_up_Ici _ (fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x)) ?_ h4
      (by norm_num)
    intro x
    have hd2 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120)
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24) x := by
      have h := (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)
      change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120) _ x at h
      convert h using 1; ring
    have hd := (hasDerivAt_exp_neg x).sub hd2
    change HasDerivAt (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120)) _ x at hd
    convert hd using 1; ring
  have h6 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - Real.exp (-x) := by
    refine step_up_Ici _ (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))
      ?_ h5 (by norm_num)
    intro x
    have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720)
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120) x := by
      have h := ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)).add
        ((hasDerivAt_pow 6 x).div_const 720)
      change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720) _ x at h
      convert h using 1; ring
    have hd := hd1.sub (hasDerivAt_exp_neg x)
    change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720 - Real.exp (-z)) _ x at hd
    convert hd using 1; ring
  have h7 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040) := by
    refine step_up_Ici _ (fun x => (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) - Real.exp (-x))
      ?_ h6 (by norm_num)
    intro x
    have hd2 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720 - z ^ 7 / 5040)
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120 - x ^ 6 / 720) x := by
      have h := (((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)).add
        ((hasDerivAt_pow 6 x).div_const 720)).sub ((hasDerivAt_pow 7 x).div_const 5040)
      change HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720 - z ^ 7 / 5040) _ x at h
      convert h using 1; ring
    have hd := (hasDerivAt_exp_neg x).sub hd2
    change HasDerivAt (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6 + z ^ 4 / 24 - z ^ 5 / 120 + z ^ 6 / 720 - z ^ 7 / 5040)) _ x at hd
    convert hd using 1; ring
  exact ⟨h6, h7⟩

theorem exp_neg_ge_taylor7 {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 ≤
      Real.exp (-y) := by
  linarith [exp_neg_taylor_chain.2 y hy]

theorem exp_neg_le_taylor6 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 := by
  linarith [exp_neg_taylor_chain.1 y hy]

theorem exp_neg_le_factorial_div_pow {v : ℝ} (hv : 0 < v) (k : ℕ) :
    Real.exp (-v) ≤ (Nat.factorial k : ℝ) / v ^ k := by
  have h1 : v ^ k / (Nat.factorial k : ℝ) ≤ Real.exp v :=
    Real.pow_div_factorial_le_exp v hv.le k
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : (0 : ℝ) < v ^ k := pow_pos hv k
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos v)]
  have h2 : v ^ k ≤ Real.exp v * (Nat.factorial k : ℝ) := by
    have := (div_le_iff₀ hfac).mp h1
    linarith
  calc (1 : ℝ) = v ^ k / v ^ k := (div_self hpow.ne').symm
    _ ≤ (Real.exp v * (Nat.factorial k : ℝ)) / v ^ k := div_le_div_of_nonneg_right h2 hpow.le
    _ = Real.exp v * ((Nat.factorial k : ℝ) / v ^ k) := by ring

end ComplexGrothendieckUB
