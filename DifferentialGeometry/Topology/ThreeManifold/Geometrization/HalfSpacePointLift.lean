module

public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold

theorem halfSpacePoint_eq_halfSpaceOneLift (s : ℝ) (hs : 0 ≤ s) :
    halfSpacePoint s hs = Manifold.halfSpaceOneLift s := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  change s = max s 0
  exact (max_eq_left hs).symm

end DifferentialGeometry.Topology.ThreeManifold
