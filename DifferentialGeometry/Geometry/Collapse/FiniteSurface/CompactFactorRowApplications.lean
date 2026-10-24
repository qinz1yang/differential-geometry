import DifferentialGeometry.Geometry.Collapse.FiniteSurface.CompactFactorRow
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceOrientationApplications

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp Manifold Function Module
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.ExactSplitting
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Integral.Measure DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry.Riemannian

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

universe u w

end DifferentialGeometry.Geometry.Collapse
