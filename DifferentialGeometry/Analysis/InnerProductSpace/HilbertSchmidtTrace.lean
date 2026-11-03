module

public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem trace_sq_le_finrank_mul_hilbertSchmidtInner (T : V →L[ℝ] V) :
    (LinearMap.trace ℝ V T.toLinearMap) ^ 2 ≤
      (Module.finrank ℝ V : ℝ) * T.hilbertSchmidtInner T := by
  let b := stdOrthonormalBasis ℝ V
  have htr : LinearMap.trace ℝ V T.toLinearMap =
      ∑ i, inner ℝ (b i) (T (b i)) :=
    LinearMap.trace_eq_sum_inner T.toLinearMap b
  have hhs : T.hilbertSchmidtInner T =
      ∑ i, inner ℝ (T (b i)) (T (b i)) :=
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum b T T
  rw [htr, hhs]
  calc
    (∑ i, inner ℝ (b i) (T (b i))) ^ 2 ≤
        (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) *
          ∑ i, (inner ℝ (b i) (T (b i))) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) *
          ∑ i, inner ℝ (T (b i)) (T (b i)) := by
      gcongr with i
      have h := real_inner_mul_inner_self_le (b i) (T (b i))
      simpa [real_inner_self_eq_norm_sq, pow_two, b.orthonormal.norm_eq_one i] using h
    _ = (Module.finrank ℝ V : ℝ) * ∑ i, inner ℝ (T (b i)) (T (b i)) := by
      simp

end DifferentialGeometry.Analysis.InnerProductSpace
