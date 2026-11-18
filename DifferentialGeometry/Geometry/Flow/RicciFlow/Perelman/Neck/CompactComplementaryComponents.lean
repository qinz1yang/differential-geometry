module

public import DifferentialGeometry.Geometry.Neck.FiniteFrontierEnd
public import DifferentialGeometry.Topology.ProperMap.HalfCylinderComponent

@[expose] public section

noncomputable section
open Set Manifold
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

end DifferentialGeometry.Geometry.Neck
