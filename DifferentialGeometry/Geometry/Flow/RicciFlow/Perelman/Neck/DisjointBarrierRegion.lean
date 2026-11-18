module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.FiniteDisjointBarriers
public import DifferentialGeometry.Geometry.Neck.DisjointBarrierRegion
public import DifferentialGeometry.Topology.Connected.CompactComponentUnion
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.FiniteCollarFrontier
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck.FiniteDisjointBarriers

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

end DifferentialGeometry.Geometry.Neck
