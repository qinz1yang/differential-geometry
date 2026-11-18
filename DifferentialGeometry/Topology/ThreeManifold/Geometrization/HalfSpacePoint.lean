module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.ThreeManifold

theorem halfSpacePoint_val_zero (s : ℝ) (hs : 0 ≤ s) : (halfSpacePoint s hs).val 0 = s := rfl

end DifferentialGeometry.Topology.ThreeManifold
