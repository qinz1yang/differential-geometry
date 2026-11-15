module

public import DifferentialGeometry.Geometry.Geodesic.ClosedGeodesic

@[expose] public section

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun)
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [NeZero (Module.finrank ℝ E)]


end DifferentialGeometry.Geometry.Riemannian.Exponential
