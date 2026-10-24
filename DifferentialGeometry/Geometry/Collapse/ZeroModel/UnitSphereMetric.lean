import DifferentialGeometry.Geometry.Curvature.Surface.PositiveCurvatureSphere
import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalSurface
import DifferentialGeometry.Topology.VectorBundle.RankOneQuotient.UnitSphereCoverOrientation

set_option autoImplicit false

noncomputable section

open Bundle Module Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

end DifferentialGeometry.Geometry.Collapse.ZeroModel
