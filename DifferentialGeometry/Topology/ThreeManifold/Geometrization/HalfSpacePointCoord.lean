module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.ThreeManifold

theorem halfSpacePoint_coord_eq (h : EuclideanHalfSpace 1) :
    halfSpacePoint (h.val 0) h.2 = h := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  rfl

end DifferentialGeometry.Topology.ThreeManifold
