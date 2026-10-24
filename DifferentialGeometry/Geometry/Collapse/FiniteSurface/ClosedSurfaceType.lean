import DifferentialGeometry.Geometry.Curvature.Surface.PeriodicGaussBonnetBinding
import DifferentialGeometry.Geometry.Curvature.Surface.PositiveCurvatureSphere
import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalSurface

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

end DifferentialGeometry.Geometry.Collapse
