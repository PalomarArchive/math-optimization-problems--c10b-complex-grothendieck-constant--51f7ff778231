module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import ComplexGrothendieckUB.ZeroQuadCert1G2
import ComplexGrothendieckUB.ZeroQuadCert1G1
import ComplexGrothendieckUB.ZeroQuadCert0G1
import ComplexGrothendieckUB.ZeroQuadCert1F1


@[expose] public section

namespace ComplexGrothendieckUB

def BilinearBound (m n : ℕ) (A : Fin m → Fin n → ℂ) (M : ℝ) : Prop :=
  ∀ (s : Fin m → ℂ) (t : Fin n → ℂ),
    (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖t j‖ ≤ 1) →
    ‖∑ i : Fin m, ∑ j : Fin n, A i j * s i * t j‖ ≤ M

noncomputable def hilbertSup (m n : ℕ) (A : Fin m → Fin n → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℂ (Fin d))
      (v : Fin n → EuclideanSpace ℂ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
      r = ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ }

theorem hilbertSup_bddAbove (m n : ℕ) (A : Fin m → Fin n → ℂ) :
    BddAbove { r : ℝ | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℂ (Fin d))
      (v : Fin n → EuclideanSpace ℂ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
      r = ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ } := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, ‖A i j‖, ?_⟩
  rintro r ⟨d, u, v, hu, hv, rfl⟩
  calc ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖
      ≤ ∑ i : Fin m, ‖∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j * inner ℂ (u i) (v j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 : ‖inner ℂ (u i) (v j)‖ ≤ 1 := by
          calc ‖inner ℂ (u i) (v j)‖ ≤ ‖u i‖ * ‖v j‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [hu i, hv j, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _) h1

theorem hilbertSup_nonempty (m n : ℕ) (A : Fin m → Fin n → ℂ) :
    { r : ℝ | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℂ (Fin d))
      (v : Fin n → EuclideanSpace ℂ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
      r = ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ }.Nonempty := by
  let e0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  exact ⟨_, 1, fun _ => e0, fun _ => e0, fun _ => he0, fun _ => he0, rfl⟩

theorem hilbertSup_nonneg (m n : ℕ) (A : Fin m → Fin n → ℂ) : 0 ≤ hilbertSup m n A := by
  rcases hilbertSup_nonempty m n A with ⟨r, hr⟩
  have h0 : 0 ≤ r := by rcases hr with ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _
  exact h0.trans (le_csSup (hilbertSup_bddAbove m n A) hr)

theorem norm_sum_inner_le_hilbertSup {m n d : ℕ} (A : Fin m → Fin n → ℂ)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ ≤ hilbertSup m n A :=
  le_csSup (hilbertSup_bddAbove m n A) ⟨d, u, v, hu, hv, rfl⟩

theorem pad_to_unit_vectors {m n d : ℕ}
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (U : Fin m → EuclideanSpace ℂ (Fin (d + m + n)))
      (V : Fin n → EuclideanSpace ℂ (Fin (d + m + n))),
      (∀ i, ‖U i‖ = 1) ∧ (∀ j, ‖V j‖ = 1) ∧
      (∀ i j, inner ℂ (U i) (V j) = inner ℂ (u i) (v j)) := by
  let U : Fin m → EuclideanSpace ℂ (Fin (d + m + n)) := fun i =>
    WithLp.toLp 2 fun k : Fin (d + m + n) =>
      if h1 : k.val < d then u i ⟨k.val, h1⟩
      else if k.val = d + i.val then (Real.sqrt (1 - ‖u i‖ ^ 2) : ℂ)
      else 0
  let V : Fin n → EuclideanSpace ℂ (Fin (d + m + n)) := fun j =>
    WithLp.toLp 2 fun k : Fin (d + m + n) =>
      if h1 : k.val < d then v j ⟨k.val, h1⟩
      else if k.val = d + m + j.val then (Real.sqrt (1 - ‖v j‖ ^ 2) : ℂ)
      else 0
  have hU_norm : ∀ i, ‖U i‖ = 1 := by
    intro i
    have hle : 0 ≤ 1 - ‖u i‖ ^ 2 := by nlinarith [hu i, norm_nonneg (u i)]
    have hsq : ‖U i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let k0 : Fin (d + m + n) := ⟨d + i.val, by omega⟩
      have hsplit : ∑ k : Fin (d + m + n), ‖U i k‖ ^ 2 =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => k.val < d), ‖U i k‖ ^ 2) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => ¬ k.val < d), ‖U i k‖ ^ 2) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit]
      have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => k.val < d), ‖U i k‖ ^ 2 =
          ‖u i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_univ _
        · intro k1 _ k2 _ h; exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
        · intro c _
          refine ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩
        · intro k hk
          have hlt : k.val < d := (Finset.mem_filter.mp hk).2
          simp [U, hlt]
      have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => ¬ k.val < d), ‖U i k‖ ^ 2 =
          1 - ‖u i‖ ^ 2 := by
        rw [Finset.sum_eq_single k0]
        · have hnlt : ¬ k0.val < d := by simp [k0]
          have heq : k0.val = d + i.val := rfl
          simp [U, heq, Real.sq_sqrt hle, abs_of_nonneg (Real.sqrt_nonneg _)]
        · intro k hk hne
          have hnlt : ¬ k.val < d := (Finset.mem_filter.mp hk).2
          have hne' : k.val ≠ d + i.val := fun h => hne (Fin.ext h)
          simp [U, hnlt, hne']
        · intro hmem
          exfalso; apply hmem
          simp [k0]
      rw [hpart1, hpart2]; ring
    nlinarith [norm_nonneg (U i)]
  have hV_norm : ∀ j, ‖V j‖ = 1 := by
    intro j
    have hle : 0 ≤ 1 - ‖v j‖ ^ 2 := by nlinarith [hv j, norm_nonneg (v j)]
    have hsq : ‖V j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let k0 : Fin (d + m + n) := ⟨d + m + j.val, by omega⟩
      have hsplit : ∑ k : Fin (d + m + n), ‖V j k‖ ^ 2 =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => k.val < d), ‖V j k‖ ^ 2) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => ¬ k.val < d), ‖V j k‖ ^ 2) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit]
      have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => k.val < d), ‖V j k‖ ^ 2 =
          ‖v j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_univ _
        · intro k1 _ k2 _ h; exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
        · intro c _
          refine ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩
        · intro k hk
          have hlt : k.val < d := (Finset.mem_filter.mp hk).2
          simp [V, hlt]
      have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => ¬ k.val < d), ‖V j k‖ ^ 2 =
          1 - ‖v j‖ ^ 2 := by
        rw [Finset.sum_eq_single k0]
        · have hnlt : ¬ (d + m + j.val < d) := by omega
          simp [V, k0, hnlt, Real.sq_sqrt hle, abs_of_nonneg (Real.sqrt_nonneg _)]
        · intro k hk hne
          have hnlt : ¬ k.val < d := (Finset.mem_filter.mp hk).2
          have hne' : k.val ≠ d + m + j.val := fun h => hne (Fin.ext h)
          simp [V, hnlt, hne']
        · intro hmem
          exfalso; apply hmem
          simp [k0]; omega
      rw [hpart1, hpart2]; ring
    nlinarith [norm_nonneg (V j)]
  have hUV_inner : ∀ i j, inner ℂ (U i) (V j) = inner ℂ (u i) (v j) := by
    intro i j
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hsplit : ∑ k : Fin (d + m + n), inner ℂ (U i k) (V j k) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => k.val < d), inner ℂ (U i k) (V j k)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => ¬ k.val < d), inner ℂ (U i k) (V j k)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + m + n) => ¬ k.val < d),
        inner ℂ (U i k) (V j k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnlt : ¬ k.val < d := (Finset.mem_filter.mp hk).2
      by_cases h1 : k.val = d + i.val
      · have h2 : d + i.val ≠ d + m + j.val := by omega
        simp [U, V, h1, h2]
      · simp [U, hnlt, h1]
    rw [hpart2, add_zero]
    refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k1 _ k2 _ h; exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
    · intro c _
      refine ⟨⟨c.val, by omega⟩, by simp [c.isLt], rfl⟩
    · intro k hk
      have hlt : k.val < d := (Finset.mem_filter.mp hk).2
      simp [U, V, hlt]
  exact ⟨U, V, hU_norm, hV_norm, hUV_inner⟩

theorem norm_sum_inner_general_le_hilbertSup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m n : ℕ} (A : Fin m → Fin n → ℂ)
    (u : Fin m → H) (v : Fin n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j)‖ ≤ hilbertSup m n A := by
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range u ∪ Set.range v)
  have hfin : (Set.range u ∪ Set.range v).Finite :=
    (Set.finite_range u).union (Set.finite_range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ hfin
  let d := Module.finrank ℂ S
  let b : OrthonormalBasis (Fin d) ℂ S := stdOrthonormalBasis ℂ S
  let u' : Fin m → EuclideanSpace ℂ (Fin d) := fun i =>
    b.repr ⟨u i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let v' : Fin n → EuclideanSpace ℂ (Fin d) := fun j =>
    b.repr ⟨v j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  have hu' : ∀ i, ‖u' i‖ ≤ 1 := by
    intro i
    change ‖b.repr ⟨u i, _⟩‖ ≤ 1
    rw [b.repr.norm_map]
    exact hu i
  have hv' : ∀ j, ‖v' j‖ ≤ 1 := by
    intro j
    change ‖b.repr ⟨v j, _⟩‖ ≤ 1
    rw [b.repr.norm_map]
    exact hv j
  have hinner : ∀ i j, inner ℂ (u i) (v j) = inner ℂ (u' i) (v' j) := by
    intro i j
    change inner ℂ (u i) (v j) = inner ℂ (b.repr ⟨u i, _⟩) (b.repr ⟨v j, _⟩)
    rw [b.repr.inner_map_map]
    rfl
  obtain ⟨U, V, hU, hV, hUV⟩ := pad_to_unit_vectors u' v' hu' hv'
  have heq : ∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (u i) (v j) =
      ∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (U i) (V j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hUV i j, hinner i j]
  rw [heq]
  exact norm_sum_inner_le_hilbertSup A U V hU hV

theorem mul_norm_pow_two_mul_eq (w : ℂ) (k : ℕ) :
    w * ((‖w‖ : ℂ) ^ (2 * k)) = w ^ (k + 1) * (star w) ^ k := by
  have hsq : ((‖w‖ : ℂ) ^ 2) = w * star w := by
    have h := Complex.mul_conj w
    rw [Complex.normSq_eq_norm_sq] at h
    simpa [Complex.star_def, sq] using h.symm
  rw [pow_mul, hsq, mul_pow, pow_succ]
  ring

theorem exists_unit_vectors_schur_power {m n d : ℕ} (k : ℕ)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ (D : ℕ) (U : Fin m → EuclideanSpace ℂ (Fin D)) (V : Fin n → EuclideanSpace ℂ (Fin D)),
      (∀ i, ‖U i‖ = 1) ∧ (∀ j, ‖V j‖ = 1) ∧
      (∀ i j, inner ℂ (U i) (V j) =
        inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k))) := by
  let Idx := (Fin (k + 1) → Fin d) × (Fin k → Fin d)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let mkVec : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin (Fintype.card Idx)) := fun x =>
    WithLp.toLp 2 fun p =>
      let ab := e.symm p
      (∏ r : Fin (k + 1), x (ab.1 r)) * (∏ s : Fin k, star (x (ab.2 s)))
  have hinner_mk : ∀ (x y : EuclideanSpace ℂ (Fin d)),
      inner ℂ (mkVec x) (mkVec y) =
        (inner ℂ x y) ^ (k + 1) * (star (inner ℂ x y)) ^ k := by
    intro x y
    rw [PiLp.inner_apply]
    have hsum : ∑ p : Fin (Fintype.card Idx), inner ℂ (mkVec x p) (mkVec y p) =
        ∑ ab : Idx,
          (∏ r : Fin (k + 1), star (x (ab.1 r)) * y (ab.1 r)) *
          (∏ s : Fin k, x (ab.2 s) * star (y (ab.2 s))) := by
      refine Fintype.sum_equiv e.symm _ _ fun p => ?_
      simp only [mkVec, RCLike.inner_apply, map_mul, map_prod, starRingEnd_apply, star_star]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    rw [hsum, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hA : ∑ a : Fin (k + 1) → Fin d, ∏ r : Fin (k + 1), star (x (a r)) * y (a r) =
        (inner ℂ x y) ^ (k + 1) := by
      rw [(Fintype.prod_sum (fun (_ : Fin (k + 1)) (c : Fin d) => star (x c) * y c)).symm]
      have h1 : ∑ c : Fin d, star (x c) * y c = inner ℂ x y := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    have hB : ∑ b : Fin k → Fin d, ∏ s : Fin k, x (b s) * star (y (b s)) =
        (star (inner ℂ x y)) ^ k := by
      rw [(Fintype.prod_sum (fun (_ : Fin k) (c : Fin d) => x c * star (y c))).symm]
      have h1 : ∑ c : Fin d, x c * star (y c) = star (inner ℂ x y) := by
        rw [PiLp.inner_apply, star_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    rw [hA, hB]
  have hnorm_mk : ∀ (x : EuclideanSpace ℂ (Fin d)), ‖x‖ = 1 → ‖mkVec x‖ = 1 := by
    intro x hx
    have hi := hinner_mk x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    simp [hx] at hi
    rcases hi with h | h
    · exact h
    · exfalso
      have hre := congrArg Complex.re h
      simp at hre
      linarith [norm_nonneg (mkVec x)]
  refine ⟨Fintype.card Idx, fun i => mkVec (u i), fun j => mkVec (v j),
    fun i => hnorm_mk (u i) (hu i), fun j => hnorm_mk (v j) (hv j), fun i j => ?_⟩
  rw [hinner_mk, mul_norm_pow_two_mul_eq]

theorem norm_sum_schur_power_le_hilbertSup {m n d : ℕ} (A : Fin m → Fin n → ℂ) (k : ℕ)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ‖∑ i : Fin m, ∑ j : Fin n,
      A i j * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k)))‖ ≤
      hilbertSup m n A := by
  obtain ⟨D, U, V, hU, hV, hUV⟩ := exists_unit_vectors_schur_power k u v hu hv
  have heq : ∑ i : Fin m, ∑ j : Fin n,
      A i j * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k))) =
      ∑ i : Fin m, ∑ j : Fin n, A i j * inner ℂ (U i) (V j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hUV i j]
  rw [heq]
  exact norm_sum_inner_le_hilbertSup A U V hU hV

theorem exists_unit_vectors_real_poly_preprocessor {m n d K : ℕ}
    (ρ : Fin (K + 1) → ℝ) (hρ : ∑ k : Fin (K + 1), |ρ k| ≤ 1)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ (D : ℕ) (U : Fin m → EuclideanSpace ℂ (Fin D)) (V : Fin n → EuclideanSpace ℂ (Fin D)),
      (∀ i, ‖U i‖ = 1) ∧ (∀ j, ‖V j‖ = 1) ∧
      (∀ i j, inner ℂ (U i) (V j) =
        ∑ k : Fin (K + 1),
          (ρ k : ℂ) * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k.val)))) := by
  have hex : ∀ k : Fin (K + 1),
      ∃ (Dk : ℕ) (Uk : Fin m → EuclideanSpace ℂ (Fin Dk)) (Vk : Fin n → EuclideanSpace ℂ (Fin Dk)),
        (∀ i, ‖Uk i‖ = 1) ∧ (∀ j, ‖Vk j‖ = 1) ∧
        (∀ i j, inner ℂ (Uk i) (Vk j) =
          inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k.val))) :=
    fun k => exists_unit_vectors_schur_power k.val u v hu hv
  choose Dk Uk Vk hUk hVk hUVk using hex
  let Idx := Σ k : Fin (K + 1), Fin (Dk k)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let sgnU : Fin (K + 1) → ℝ := fun k => if 0 ≤ ρ k then Real.sqrt |ρ k| else -Real.sqrt |ρ k|
  let sgnV : Fin (K + 1) → ℝ := fun k => Real.sqrt |ρ k|
  have hsgn_mul : ∀ k, sgnU k * sgnV k = ρ k := by
    intro k
    by_cases h : 0 ≤ ρ k
    · simp only [sgnU, sgnV, h, ↓reduceIte, abs_of_nonneg h, Real.mul_self_sqrt h]
    · have hlt : ρ k < 0 := lt_of_not_ge h
      simp only [sgnU, sgnV, h, ↓reduceIte, neg_mul, abs_of_neg hlt, Real.mul_self_sqrt (neg_nonneg.mpr hlt.le), neg_neg]
  let u0 : Fin m → EuclideanSpace ℂ (Fin (Fintype.card Idx)) := fun i =>
    WithLp.toLp 2 fun p =>
      let kc := e.symm p
      (sgnU kc.1 : ℂ) * Uk kc.1 i kc.2
  let v0 : Fin n → EuclideanSpace ℂ (Fin (Fintype.card Idx)) := fun j =>
    WithLp.toLp 2 fun p =>
      let kc := e.symm p
      (sgnV kc.1 : ℂ) * Vk kc.1 j kc.2
  have hu0_norm : ∀ i, ‖u0 i‖ ≤ 1 := by
    intro i
    have hsq : ‖u0 i‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ p : Fin (Fintype.card Idx), ‖u0 i p‖ ^ 2 =
          ∑ k : Fin (K + 1), ∑ c : Fin (Dk k), ‖(sgnU k : ℂ) * Uk k i c‖ ^ 2 :=
        (Fintype.sum_equiv e.symm _ (fun kc => ‖(sgnU kc.1 : ℂ) * Uk kc.1 i kc.2‖ ^ 2)
          fun _ => rfl).trans (Fintype.sum_sigma _)
      rw [h1]
      have h2 : ∀ k : Fin (K + 1),
          ∑ c : Fin (Dk k), ‖(sgnU k : ℂ) * Uk k i c‖ ^ 2 = |ρ k| := by
        intro k
        have h3 : ∑ c : Fin (Dk k), ‖(sgnU k : ℂ) * Uk k i c‖ ^ 2 =
            |sgnU k| ^ 2 * ∑ c : Fin (Dk k), ‖Uk k i c‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        rw [h3, ← EuclideanSpace.norm_sq_eq, hUk k i, one_pow, mul_one]
        by_cases hk : 0 ≤ ρ k <;> simp [sgnU, hk, Real.sq_sqrt (abs_nonneg _)]
      simp_rw [h2]
      exact hρ
    nlinarith [norm_nonneg (u0 i)]
  have hv0_norm : ∀ j, ‖v0 j‖ ≤ 1 := by
    intro j
    have hsq : ‖v0 j‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ p : Fin (Fintype.card Idx), ‖v0 j p‖ ^ 2 =
          ∑ k : Fin (K + 1), ∑ c : Fin (Dk k), ‖(sgnV k : ℂ) * Vk k j c‖ ^ 2 :=
        (Fintype.sum_equiv e.symm _ (fun kc => ‖(sgnV kc.1 : ℂ) * Vk kc.1 j kc.2‖ ^ 2)
          fun _ => rfl).trans (Fintype.sum_sigma _)
      rw [h1]
      have h2 : ∀ k : Fin (K + 1),
          ∑ c : Fin (Dk k), ‖(sgnV k : ℂ) * Vk k j c‖ ^ 2 = |ρ k| := by
        intro k
        have h3 : ∑ c : Fin (Dk k), ‖(sgnV k : ℂ) * Vk k j c‖ ^ 2 =
            |sgnV k| ^ 2 * ∑ c : Fin (Dk k), ‖Vk k j c‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        rw [h3, ← EuclideanSpace.norm_sq_eq, hVk k j, one_pow, mul_one]
        simp [sgnV, Real.sq_sqrt (abs_nonneg _)]
      simp_rw [h2]
      exact hρ
    nlinarith [norm_nonneg (v0 j)]
  have huv0 : ∀ i j, inner ℂ (u0 i) (v0 j) =
      ∑ k : Fin (K + 1),
        (ρ k : ℂ) * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k.val))) := by
    intro i j
    rw [PiLp.inner_apply]
    have h1 : ∑ p : Fin (Fintype.card Idx), inner ℂ (u0 i p) (v0 j p) =
        ∑ k : Fin (K + 1), ∑ c : Fin (Dk k),
          inner ℂ ((sgnU k : ℂ) * Uk k i c) ((sgnV k : ℂ) * Vk k j c) :=
      (Fintype.sum_equiv e.symm _
        (fun kc => inner ℂ ((sgnU kc.1 : ℂ) * Uk kc.1 i kc.2) ((sgnV kc.1 : ℂ) * Vk kc.1 j kc.2))
        fun _ => rfl).trans (Fintype.sum_sigma _)
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ∑ c : Fin (Dk k),
        inner ℂ ((sgnU k : ℂ) * Uk k i c) ((sgnV k : ℂ) * Vk k j c) =
        ((sgnU k * sgnV k : ℝ) : ℂ) * inner ℂ (Uk k i) (Vk k j) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [RCLike.inner_apply, Complex.conj_ofReal]
      ring
    rw [h2, hsgn_mul k, hUVk k i j]
  obtain ⟨U, V, hU, hV, hUV⟩ := pad_to_unit_vectors u0 v0 hu0_norm hv0_norm
  exact ⟨_, U, V, hU, hV, fun i j => (hUV i j).trans (huv0 i j)⟩

theorem haagerup_duality_bound {m n : ℕ} (A : Fin m → Fin n → ℂ) (M W q0 : ℝ)
    (q : ℕ → ℂ) (hq0 : q 0 = (q0 : ℂ)) (hq_sum : Summable (fun k => ‖q k‖))
    (hdenom : 0 < q0 - ∑' k : ℕ, ‖q (k + 1)‖)
    (hker : ∀ (d : ℕ) (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
      (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ‖∑ i : Fin m, ∑ j : Fin n, A i j *
        (∑' k : ℕ, q k * (inner ℂ (u i) (v j) * ((‖inner ℂ (u i) (v j)‖ : ℂ) ^ (2 * k))))‖ ≤ W * M) :
    hilbertSup m n A ≤ (W / (q0 - ∑' k : ℕ, ‖q (k + 1)‖)) * M := by
  have hq0_pos : 0 < q0 := by
    have hnn : 0 ≤ ∑' k : ℕ, ‖q (k + 1)‖ := tsum_nonneg fun k => norm_nonneg _
    linarith
  have hsum_shift : Summable (fun k : ℕ => ‖q (k + 1)‖) :=
    (summable_nat_add_iff 1).mpr hq_sum
  have hstep : q0 * hilbertSup m n A ≤ W * M + (∑' k : ℕ, ‖q (k + 1)‖) * hilbertSup m n A := by
    have hle_sup : hilbertSup m n A ≤
        (W * M + (∑' k : ℕ, ‖q (k + 1)‖) * hilbertSup m n A) / q0 := by
      refine csSup_le (hilbertSup_nonempty m n A) ?_
      rintro r ⟨d, u, v, hu, hv, rfl⟩
      rw [le_div_iff₀ hq0_pos]
      let w : Fin m → Fin n → ℂ := fun i j => inner ℂ (u i) (v j)
      have hw_le : ∀ i j, ‖w i j‖ ≤ 1 := fun i j => by
        calc ‖inner ℂ (u i) (v j)‖ ≤ ‖u i‖ * ‖v j‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [hu i, hv j, mul_one]
      let term : ℕ → ℂ := fun k =>
        ∑ i : Fin m, ∑ j : Fin n, A i j * (q k * (w i j * ((‖w i j‖ : ℂ) ^ (2 * k))))
      have hterm_norm : ∀ k, ‖term k‖ ≤ ‖q k‖ * hilbertSup m n A := by
        intro k
        have heq : term k = q k * ∑ i : Fin m, ∑ j : Fin n,
            A i j * (w i j * ((‖w i j‖ : ℂ) ^ (2 * k))) := by
          simp only [term, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [heq, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_schur_power_le_hilbertSup A k u v hu hv)
          (norm_nonneg _)
      have hterm_summable_norm : Summable (fun k => ‖term k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm
          (hq_sum.mul_right (hilbertSup m n A))
      have hterm_summable : Summable term := hterm_summable_norm.of_norm
      have hswap : ∑ i : Fin m, ∑ j : Fin n, A i j *
            (∑' k : ℕ, q k * (w i j * ((‖w i j‖ : ℂ) ^ (2 * k)))) =
          ∑' k : ℕ, term k := by
        have hij_summable : ∀ i j, Summable (fun k : ℕ =>
            A i j * (q k * (w i j * ((‖w i j‖ : ℂ) ^ (2 * k))))) := by
          intro i j
          refine Summable.of_norm_bounded (hq_sum.mul_left ‖A i j‖) fun k => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _)]
          have h1 : ‖w i j‖ * ‖w i j‖ ^ (2 * k) ≤ 1 := by
            have := hw_le i j
            have h2 : ‖w i j‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg _) this
            nlinarith [norm_nonneg (w i j)]
          calc ‖A i j‖ * (‖q k‖ * (‖w i j‖ * ‖w i j‖ ^ (2 * k)))
              ≤ ‖A i j‖ * (‖q k‖ * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (norm_nonneg _)
            _ = ‖A i j‖ * ‖q k‖ := by ring
        have h1 : ∀ i, ∑ j : Fin n, A i j *
              (∑' k : ℕ, q k * (w i j * ((‖w i j‖ : ℂ) ^ (2 * k)))) =
            ∑' k : ℕ, ∑ j : Fin n, A i j * (q k * (w i j * ((‖w i j‖ : ℂ) ^ (2 * k)))) := by
          intro i
          simp_rw [← tsum_mul_left]
          rw [Summable.tsum_finsetSum fun j _ => hij_summable i j]
        simp_rw [h1]
        rw [Summable.tsum_finsetSum]
        intro i _
        exact summable_sum fun j _ => hij_summable i j
      have hbound : ‖∑' k : ℕ, term k‖ ≤ W * M := by
        rw [← hswap]
        exact hker d u v hu hv
      have hsplit : ∑' k : ℕ, term k = term 0 + ∑' k : ℕ, term (k + 1) :=
        hterm_summable.tsum_eq_zero_add
      have hterm0 : ‖term 0‖ = q0 * ‖∑ i : Fin m, ∑ j : Fin n, A i j * w i j‖ := by
        have heq : term 0 = (q0 : ℂ) * ∑ i : Fin m, ∑ j : Fin n, A i j * w i j := by
          simp only [term, hq0, mul_zero, pow_zero, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0_pos.le]
      have htail : ‖∑' k : ℕ, term (k + 1)‖ ≤ (∑' k : ℕ, ‖q (k + 1)‖) * hilbertSup m n A := by
        have hs1 : Summable (fun k => ‖term (k + 1)‖) :=
          (summable_nat_add_iff 1).mpr hterm_summable_norm
        calc ‖∑' k : ℕ, term (k + 1)‖
            ≤ ∑' k : ℕ, ‖term (k + 1)‖ := norm_tsum_le_tsum_norm hs1
          _ ≤ ∑' k : ℕ, ‖q (k + 1)‖ * hilbertSup m n A :=
              hs1.tsum_le_tsum (fun k => hterm_norm (k + 1)) (hsum_shift.mul_right _)
          _ = (∑' k : ℕ, ‖q (k + 1)‖) * hilbertSup m n A := tsum_mul_right
      have htri : ‖term 0‖ - ‖∑' k : ℕ, term (k + 1)‖ ≤ ‖term 0 + ∑' k : ℕ, term (k + 1)‖ := by
        have h := norm_sub_norm_le (term 0) (- ∑' k : ℕ, term (k + 1))
        simpa [sub_neg_eq_add] using h
      rw [← hsplit] at htri
      linarith [hterm0, htail, hbound, htri]
    exact (le_div_iff₀' hq0_pos).mp hle_sup
  have hmain : (q0 - ∑' k : ℕ, ‖q (k + 1)‖) * hilbertSup m n A ≤ W * M := by linarith
  calc hilbertSup m n A
      ≤ (W * M) / (q0 - ∑' k : ℕ, ‖q (k + 1)‖) := (le_div_iff₀' hdenom).mpr hmain
    _ = (W / (q0 - ∑' k : ℕ, ‖q (k + 1)‖)) * M := by ring

end ComplexGrothendieckUB
