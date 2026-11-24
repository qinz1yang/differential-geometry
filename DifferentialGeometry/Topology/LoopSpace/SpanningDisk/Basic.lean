module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

theorem diskTrace_eq_iff {Q : Type*} [TopologicalSpace Q] (u : C(closedDisk, Q))
    (γ : freeLoop Q) :
    diskTrace u = γ ↔ ∀ θ : loopCircle, u (diskBoundary θ) = γ θ := by
  constructor
  · intro h θ
    exact congrFun (congrArg DFunLike.coe h) θ
  · intro h
    exact ContinuousMap.ext h

end DifferentialGeometry.Topology
