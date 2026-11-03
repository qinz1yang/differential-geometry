module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.SquaredDistanceCoordinate
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.ExactSplitting

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance nezero_finrank_euclidean_three_surfaceCarrierApplications :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; decide⟩

universe u

end DifferentialGeometry.Geometry.Collapse
