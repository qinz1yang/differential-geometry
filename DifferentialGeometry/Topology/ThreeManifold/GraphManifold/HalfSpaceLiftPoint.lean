module

public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem halfSpaceOneLift_eq_halfSpacePoint_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    DifferentialGeometry.Topology.Manifold.halfSpaceOneLift s = halfSpacePoint s hs :=
  (halfPoint_eq_self (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift s) hs
    (max_eq_left hs).symm).symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
