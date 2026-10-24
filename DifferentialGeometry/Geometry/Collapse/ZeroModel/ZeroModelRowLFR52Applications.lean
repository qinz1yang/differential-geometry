import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelRow
import DifferentialGeometry.Geometry.Collapse.ZeroModel.ZeroModelRowLFR52
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBoundary

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

universe uB uF uV uN

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

end DifferentialGeometry.Geometry.Collapse.ZeroModel
