module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Time
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRmAlgebra
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.CircleProduct
public import DifferentialGeometry.Geometry.Metric.ProductLine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "S1" => AddCircle (1 : ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isSolutionOn_const_flatCircle (D : RealTimeInterval) :
    IsSolutionOn (SolutionOn.const AddCircle.flatMetric D) :=
  isSolutionOn_const_of_ricciTensor_eq_zero _ (ricciTensor_eq_zero_of_modelReal _) D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def circleProductFlow (hdim : Module.finrank ℝ E = 2) {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    SolutionOn (I := circleProductModel I hdim) (M := M × S1) D :=
  (S.prod (SolutionOn.const AddCircle.flatMetric D)).pullback (circleProductChange I M hdim).symm

theorem isSolutionOn_circleProductFlow [BoundarylessManifold I M]
    (hdim : Module.finrank ℝ E = 2) {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) :
    IsSolutionOn (circleProductFlow hdim S) :=
  IsSolutionOn.pullback _ (isSolutionOn_prod S hS _ (isSolutionOn_const_flatCircle D)) _

omit [I.Boundaryless] in
theorem circleProductFlow_metric_pullback (hdim : Module.finrank ℝ E = 2)
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) :
    Diffeomorph.pullbackMetricCross ((circleProductFlow hdim S).family.metric t)
      (circleProductChange I M hdim) = (S.family.metric t).prod AddCircle.flatMetric :=
  SmoothRiemannianMetric.pullback_transContinuousLinearEquiv _ _

theorem circleProductFlow_curvatureNormSq [CompactSpace M] [BoundarylessManifold I M]
    (hdim : Module.finrank ℝ E = 2) {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (p : M × S1) :
    curvatureNormSq (circleProductFlow hdim S) (circleProductFlow hdim S).base.rm04 t p =
      S.scalar t p.1 ^ 2 := by
  rw [curvatureNormSq_apply]
  change Tensor0SBundle.normSq0S
      (Diffeomorph.pullbackMetricCross ((S.family.metric t).prod AddCircle.flatMetric)
        (circleProductChange I M hdim).symm) p 4
      (metricRm04 (Diffeomorph.pullbackMetricCross
        ((S.family.metric t).prod AddCircle.flatMetric) (circleProductChange I M hdim).symm) p) =
    S.scalar t p.1 ^ 2
  rw [metricRm04_apply, CheegerGromovCompactness.riemannNormSq_cross]
  have h := normSq0S_iterCov_curvatureTensor_prod_of_flat (S.family.metric t) AddCircle.flatMetric
    metricRm04At_flatCircle 0 p
  exact h.trans (Curvature.metricRm_normSq_eq_scalar_sq_of_finrank_two (S.family.metric t) hdim p.1)

end DifferentialGeometry.Geometry
