module

public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Geometry.Metric.Homogeneous
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Thurston.Models.CoordinateHomogeneity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [LocallyCompactSpace M]
  [Nonempty M]

theorem coordinateModelMetric_complete (k : CoordinateModel) :
    RiemannianMetricComplete (coordinateModelMetric k) :=
  homogeneousMetric_complete _ (coordinateModelMetric_homogeneous k)

theorem coordinateModels_have_complete_atlases (k : CoordinateModel) :
    CompleteModelAtlas (coordinateModelMetric k) (coordinateModelMetric k) :=
  ⟨homogeneousMetric_complete _ (coordinateModelMetric_homogeneous k), ModelAtlas.refl _⟩

def CoordinateModel.thurstonModel : CoordinateModel → ThurstonModel
  | .hyperbolic => .hyperbolic
  | .hyperbolicProduct => .hyperbolicProduct
  | .universalSL2 => .universalSL2
  | .nil => .nil
  | .sol => .sol

theorem coordinateModelMetric_hasThurstonAtlas (k : CoordinateModel) :
    HasThurstonAtlas (coordinateModelMetric k) k.thurstonModel := by
  cases k <;> exact coordinateModelMetric_atlas _

def coordinateGeometricStructure (k : CoordinateModel) (hk : k ≠ .hyperbolic) :
    GeometricStructure (𝓡 3) ModelCoordinates where
  model := k.thurstonModel
  metric := coordinateModelMetric k
  complete := homogeneousMetric_complete _ (coordinateModelMetric_homogeneous k)
  atlas := coordinateModelMetric_hasThurstonAtlas k
  hyperbolic_finite_volume := by cases k <;> simp_all [CoordinateModel.thurstonModel]

end DifferentialGeometry.Geometry
