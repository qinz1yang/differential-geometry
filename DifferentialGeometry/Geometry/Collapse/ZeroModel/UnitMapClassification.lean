import DifferentialGeometry.Geometry.Collapse.ZeroModel.FlatTorusInvolution
import DifferentialGeometry.Geometry.Collapse.ZeroModel.SphereInvolutionApplications

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.VectorBundle

open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Geometry.Collapse.ZeroModel

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

end DifferentialGeometry.Topology.VectorBundle
