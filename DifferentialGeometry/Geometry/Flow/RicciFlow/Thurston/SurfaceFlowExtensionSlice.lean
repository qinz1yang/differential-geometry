import DifferentialGeometry.Geometry.Thurston.SurfaceFlowExtensionProduct
import DifferentialGeometry.Geometry.Thurston.SurfaceFlowExtensionSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.Thurston.SurfaceFlowExtensionProduct

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "S1" => AddCircle (1 : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sliceMetric_circleProductFlow (hdim : Module.finrank ℝ E = 2) (θ : S1)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) :
    sliceMetric hdim θ ((circleProductFlow hdim S).family.metric t) = S.family.metric t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [sliceMetric_inner, circleProductFlow_metric_pullback]
  erw [SmoothRiemannianMetric.prod_inner]
  change (S.family.metric t).inner x v w + AddCircle.flatMetric.inner θ 0 0 = _
  simp

end DifferentialGeometry.Geometry
