module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

universe u

structure FlowSequence where
  interval : ℕ → RealTimeInterval
  term : ∀ i, PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel (interval i)

def FlowSequence.atTime (X : FlowSequence.{u}) (t : ℝ) : PointedRiemannianSeq Topology.Manifold.ThreeSpaceModel :=
  ⟨fun i => (X.term i).atTime t⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
