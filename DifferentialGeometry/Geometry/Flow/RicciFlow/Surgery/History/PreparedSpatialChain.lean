module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

@[expose] public section


set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def preparedSpatialHorizon : ℕ → ℝ
  | 0 => 0
  | n + 1 => (3 : ℝ) ^ n

namespace PreparedSpatialChain

open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint overlapCastPoint_heq overlap_spatialWitness_transport)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)

end PreparedSpatialChain
end DifferentialGeometry.RicciFlow.Surgery
