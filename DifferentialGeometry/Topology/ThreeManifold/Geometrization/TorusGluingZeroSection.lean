module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

namespace DifferentialGeometry.Topology.ThreeManifold

theorem TwistedCover.zero_mem_signedCollarSource (t : Torus) : ((t, 0) : Torus × ℝ) ∈ signedCollarSource :=
  ⟨by norm_num, by norm_num⟩

end DifferentialGeometry.Topology.ThreeManifold
