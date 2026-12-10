module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Compactness.Foundations

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u

structure FlowSequence where
  interval : ℕ → Analysis.TimeInterval.RealTimeInterval
  term : ∀ i, PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (interval i)

def FlowSequence.atTime (X : FlowSequence.{u}) (t : ℝ) : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel :=
  ⟨fun i => (X.term i).atTime t⟩

end DifferentialGeometry.RicciFlow.Compactness.Foundations
