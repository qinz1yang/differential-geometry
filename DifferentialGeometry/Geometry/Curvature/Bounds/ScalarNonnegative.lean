module

public import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricScalarAt_nonnegative_of_sectional_nonnegative
    (g : SmoothRiemannianMetric I M)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ metricRm04StandardAt (I := I) g x v w w v)
    (x : M) : 0 ≤ metricScalarAt (I := I) g x := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := I) g x
  rw [Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal
    g b hb]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hsec x (b j) (b i)

end DifferentialGeometry.Geometry.Curvature
