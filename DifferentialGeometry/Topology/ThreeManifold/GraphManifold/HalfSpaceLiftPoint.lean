module

public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem halfSpaceOneLift_eq_halfSpacePoint_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    DifferentialGeometry.Topology.Manifold.halfSpaceOneLift s = halfSpacePoint s hs :=
  DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq (halfSpacePoint s hs) rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
