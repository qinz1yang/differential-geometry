module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem eq_id_of_forall_quarterTurn_inner_eq
    {m : ℕ} [Nonempty (Fin m)]
    {Q : Fin m → Fin m → EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)}
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hsym : ∀ u v, inner ℝ (T u) v = inner ℝ (T v) u)
    (hpos : ∀ u, 0 ≤ inner ℝ (T u) u)
    (hnorm : ‖T‖ = 1)
    (hQfirst : ∀ i j : Fin m, Q i j (EuclideanSpace.basisFun (Fin m) ℝ i) =
      -EuclideanSpace.basisFun (Fin m) ℝ j)
    (hQsecond : ∀ (i j : Fin m), i ≠ j →
      Q i j (EuclideanSpace.basisFun (Fin m) ℝ j) = EuclideanSpace.basisFun (Fin m) ℝ i)
    (hQ : ∀ (i j : Fin m), i ≠ j → ∀ u v,
      inner ℝ (T (Q i j u)) (Q i j v) = inner ℝ (T u) v) :
    T = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  classical
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let k : Fin m := Classical.choice inferInstance
  let c : ℝ := inner ℝ (T (b k)) (b k)
  have hd (i j : Fin m) :
      inner ℝ (T (b i)) (b i) = inner ℝ (T (b j)) (b j) := by
    by_cases hij : i = j
    · rw [hij]
    · have h := hQ i j hij (b i) (b i)
      rw [hQfirst i j, map_neg, inner_neg_left, inner_neg_right, neg_neg] at h
      exact h.symm
  have ho (i j : Fin m) (hij : i ≠ j) :
      inner ℝ (T (b i)) (b j) = 0 := by
    have h := hQ i j hij (b i) (b j)
    rw [hQfirst i j, hQsecond i j hij, map_neg, inner_neg_left,
      hsym (b j) (b i)] at h
    linarith
  have hb (i : Fin m) : T (b i) = c • b i := by
    ext j
    have he : inner ℝ (T (b i)) (b j) = (T (b i)) j := by
      simp only [b, EuclideanSpace.inner_basisFun_real]
    rw [← he]
    by_cases hij : i = j
    · subst j
      have hc : (c • b i) i = c := by
        simp only [PiLp.smul_apply, b, EuclideanSpace.basisFun_apply, smul_eq_mul]
        rw [PiLp.single_apply, ite_eq_left rfl, mul_one]
      rw [hc]
      exact hd i k
    · rw [ho i j hij]
      simp only [PiLp.smul_apply, b, EuclideanSpace.basisFun_apply, smul_eq_mul,
        PiLp.single_apply, ite_eq_right (Ne.symm hij), mul_zero]
  have hT : T = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      T x = T (∑ i : Fin m, b.repr x i • b i) := by rw [b.sum_repr]
      _ = ∑ i : Fin m, b.repr x i • T (b i) := by simp
      _ = ∑ i : Fin m, b.repr x i • (c • b i) := by simp only [hb]
      _ = c • ∑ i : Fin m, b.repr x i • b i := by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul, mul_comm]
      _ = c • x := by rw [b.sum_repr]
  have hc : 0 ≤ c := hpos (b k)
  rw [hT, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg hc] at hnorm
  rw [hT, hnorm, one_smul]

end DifferentialGeometry.Analysis.InnerProductSpace
