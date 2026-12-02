module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConditionalLastSlabClosedness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventPrefixEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalSlabLateHamiltonIvey
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedDepthHamiltonIveyExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

namespace ObservedHistory

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

end ObservedHistory

end Topology

end Surgery

end RicciFlow

end DifferentialGeometry
