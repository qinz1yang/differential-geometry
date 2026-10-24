import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Cone

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3) :
    metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) ↔
      ∀ v w : TangentSpace I x, 0 ≤ metricRm04StandardAt g x v w w v := by
  simpa only [metricAlgebraicCurvatureTensorAt_coe, metricRm04StandardAt] using
    mem_algebraicCurvatureOperatorNonnegativeCone_iff_forall_sectionalNonnegative
      (I := I) (M := M) hdim (metricAlgebraicCurvatureTensorAt g x)

end DifferentialGeometry.Geometry.Curvature
