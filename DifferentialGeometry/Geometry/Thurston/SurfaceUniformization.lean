import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetric
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA2
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricLimit
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricModel

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "E2" => EuclideanSpace ℝ (Fin 2)

end DifferentialGeometry.Geometry
