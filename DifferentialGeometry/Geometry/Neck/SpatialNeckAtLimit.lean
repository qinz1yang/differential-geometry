module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, 0, 0} ThreeSpaceModel} {L : PointedRiemannianManifold.{u, 0, 0} ThreeSpaceModel}
  {f : ℕ → ℕ} {F : PointedRiemannianConvergenceMaps X L f}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
