module

public import DifferentialGeometry.Topology.Manifold.TorusCollar
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

noncomputable section

open Function Manifold Set

open DifferentialGeometry DifferentialGeometry.Topology

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isBoundaryPoint_halfCollarZero {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (ℓ : PartialDiffeomorph halfCollarModel J (Torus × EuclideanHalfSpace 1) N ∞)
    (hs : ℓ.source = halfCollarSource) (t : Torus) : J.IsBoundaryPoint (ℓ (t, halfZero)) := by
  have hmem : (t, halfZero) ∈ ℓ.source := hs ▸ by
    change (0 : ℝ) < 1
    norm_num
  exact ((ℓ.isLocalDiffeomorphAt halfCollarModel J ∞ hmem).isBoundaryPoint_iff (by simp)).mp
    (DifferentialGeometry.Topology.Manifold.halfCollar_isBoundaryPoint_halfZero t)

end DifferentialGeometry.Topology.ThreeManifold
